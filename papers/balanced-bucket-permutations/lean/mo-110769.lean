import OMAStatements.S_mo_110769

-- Problem: Permutations & Balanced Distribution
-- Upstream: formal-conjectures statements/mo-110769.lean:0 (declaration OMA.S_mo_110769.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO110769

open Finset OMA.S_mo_110769

/-- Natural-number version of `wins`. -/
noncomputable def winsNat {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (S : Finset A) (a : A) : ℕ := by
  classical
  exact ∑ i : R, if ∀ b ∈ S.erase a, rank i a < rank i b then 1 else 0

lemma wins_eq_nat {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (S : Finset A) (a : A) :
    wins rank S a = (winsNat rank S a : ℝ) := by
  classical
  unfold wins winsNat
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- If each row's ranking is injective and `S` is nonempty, then the wins across `S` sum to
`Fintype.card R`. -/
lemma sum_wins_eq_card {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    {S : Finset A} (hS : S.Nonempty) :
    ∑ a ∈ S, wins rank S a = (Fintype.card R : ℝ) := by
  classical
  unfold wins
  rw [Finset.sum_comm]
  have hrow : ∀ i : R,
      (∑ a ∈ S, if ∀ b ∈ S.erase a, rank i a < rank i b then (1 : ℝ) else 0) = 1 := by
    intro i
    obtain ⟨a₀, ha₀S, hmin⟩ := Finset.exists_min_image S (rank i) hS
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos]
      intro b hb
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb
      have hne : b ≠ a₀ := Finset.ne_of_mem_erase hb
      have hle : rank i a₀ ≤ rank i b := hmin b hbS
      have hneq : rank i a₀ ≠ rank i b := fun h => hne (hinj i h).symm
      omega
    · intro a haS hne
      rw [if_neg]
      intro hlt
      have ha₀_er : a₀ ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, ha₀S⟩
      have h1 := hlt a₀ ha₀_er
      have h2 := hmin a haS
      omega
    · intro hnot
      exact (hnot ha₀S).elim
  simp_rw [hrow]
  simp

lemma sum_winsNat_eq_card {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    {S : Finset A} (hS : S.Nonempty) :
    ∑ a ∈ S, winsNat rank S a = Fintype.card R := by
  have h := sum_wins_eq_card rank hinj hS
  have h2 : (∑ a ∈ S, (winsNat rank S a : ℝ)) = (Fintype.card R : ℝ) := by
    simpa [wins_eq_nat] using h
  exact_mod_cast h2

/-- If all pairwise differences on `S` are at most `g`, then each bucket is within `g` of the
average `card R / S.card`. -/
lemma wins_sub_avg_le {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    {S : Finset A} {a : A} (ha : a ∈ S) {g : ℝ}
    (hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ g) :
    |wins rank S a - (Fintype.card R : ℝ) / (S.card : ℝ)| ≤ g := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ b ∈ S, wins rank S b = (Fintype.card R : ℝ) :=
    sum_wins_eq_card rank hinj hS
  have hdiff :
      wins rank S a - (Fintype.card R : ℝ) / (S.card : ℝ) =
        (∑ b ∈ S, (wins rank S a - wins rank S b)) / (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    field_simp [hcard_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
  calc
    |∑ b ∈ S, (wins rank S a - wins rank S b)|
        ≤ ∑ b ∈ S, |wins rank S a - wins rank S b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ S, g := Finset.sum_le_sum fun b hb => hbal a ha b hb
    _ = g * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- If `S.card ∣ Fintype.card R` and pairwise win differences on `S` are at most `1`, then every
bucket in `S` wins the exact quotient `Fintype.card R / S.card`. -/
lemma wins_eq_avg_of_gap_one_dvd {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, Function.Injective (rank i))
    {S : Finset A} {q : ℕ} (hS : S.Nonempty)
    (hmul : Fintype.card R = S.card * q)
    (hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ 1) :
    ∀ a ∈ S, wins rank S a = (q : ℝ) := by
  have hsumN : ∑ x ∈ S, winsNat rank S x = S.card * q := by
    rw [← hmul]
    exact sum_winsNat_eq_card rank hinj hS
  have hbalN : ∀ x ∈ S, ∀ y ∈ S, winsNat rank S x ≤ winsNat rank S y + 1 := by
    intro x hx y hy
    have h := hbal x hx y hy
    rw [wins_eq_nat, wins_eq_nat, abs_le] at h
    have h2 : (winsNat rank S x : ℝ) ≤ (winsNat rank S y : ℝ) + 1 := by linarith
    exact_mod_cast h2
  intro a ha
  rw [wins_eq_nat]
  suffices h : winsNat rank S a = q by exact_mod_cast h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ∀ x ∈ S, winsNat rank S x ≤ q := by
      intro x hx
      have := hbalN x hx a ha
      omega
    have hstrict : ∑ x ∈ S, winsNat rank S x < ∑ _x ∈ S, q := by
      exact Finset.sum_lt_sum hle ⟨a, ha, hlt⟩
    rw [Finset.sum_const, smul_eq_mul] at hstrict
    omega
  · have hge : ∀ x ∈ S, q ≤ winsNat rank S x := by
      intro x hx
      have := hbalN a ha x hx
      omega
    have hstrict : ∑ _x ∈ S, q < ∑ x ∈ S, winsNat rank S x := by
      exact Finset.sum_lt_sum hge ⟨a, ha, hgt⟩
    rw [Finset.sum_const, smul_eq_mul] at hstrict
    omega

/-- Beta integral identity: `∫ x in 0..1, x^a * (1 - x)^b = a! * b! / (a + b + 1)!`. -/
lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
    rw [Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha, ha1]
  | succ b ih =>
    let u : ℝ → ℝ := fun x => (1 - x) ^ (b + 1)
    let u' : ℝ → ℝ := fun x => -((b + 1 : ℝ) * (1 - x) ^ b)
    let v : ℝ → ℝ := fun x => x ^ (a + 1) / ((a + 1 : ℝ))
    let v' : ℝ → ℝ := fun x => x ^ a
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 := h1.pow (b + 1)
      refine h2.congr_deriv ?_
      dsimp [u']
      push_cast
      ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
      intro x _
      have ha1 : ((a + 1 : ℝ)) ≠ 0 := by positivity
      have h1 := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℝ))
      refine h1.congr_deriv ?_
      dsimp [v']
      push_cast
      field_simp [ha1]
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hv' : IntervalIntegrable v' MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp [u, v]
      simp [zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
    have hstep :
        ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
          ((b + 1 : ℝ) / ((a + 1 : ℝ))) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      have hL :
          (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
            ∫ x in (0 : ℝ)..1, u x * v' x := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp [u, v']
        ring
      rw [hL, hibp, hbdry, zero_sub]
      have hR :
          (∫ x in (0 : ℝ)..1, u' x * v x) =
            -(((b + 1 : ℝ) / ((a + 1 : ℝ))) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp [u', v]
        ring
      rw [hR, neg_neg]
    rw [hstep, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hfac : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [ha1, hfac]

/-- Conjunct 1: Classical existence of a deterministic builder `build`. -/
lemma part1_build :
    ∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g := by
  classical
  refine ⟨fun n m g =>
    if h : ∃ r : Fin m → Equiv.Perm (Fin n), balanced (fun i a => (r i a).val) g
    then some h.choose else none, fun n m g => ?_⟩
  by_cases h : ∃ r : Fin m → Equiv.Perm (Fin n), balanced (fun i a => (r i a).val) g
  · simp only [dif_pos h, Option.isSome_some, true_iff, Option.some.injEq]
    refine ⟨h, fun r hr => ?_⟩
    subst hr
    exact h.choose_spec
  · simp [h]

/-- Conjunct 5: Two opposite linear orderings achieve balance gap `1` for every `n`. -/
lemma part5_opposite (n : ℕ) : balanced (@opposite n) 1 := by
  intro S a b ha hb
  by_cases hab : a = b
  · subst hab
    simp
  · have hbound : ∀ x ∈ S, 0 ≤ wins (@opposite n) S x ∧ wins (@opposite n) S x ≤ 1 := by
      intro x hx
      obtain ⟨y, hy⟩ : (S.erase x).Nonempty := by
        by_cases hxa : x = a
        · exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hab (hxa ▸ h.symm), hb⟩⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨Ne.symm hxa, ha⟩⟩
      unfold wins
      rw [Fintype.sum_bool]
      have hnotboth :
          ¬ ((∀ z ∈ S.erase x, opposite true x < opposite true z) ∧
             (∀ z ∈ S.erase x, opposite false x < opposite false z)) := by
        rintro ⟨h1, h2⟩
        have h1y := h1 y hy
        have h2y := h2 y hy
        simp [opposite] at h1y h2y
        have hxlt : x.val < n := x.isLt
        have hylt : y.val < n := y.isLt
        omega
      split_ifs with h1 h2
      · exact (hnotboth ⟨h1, h2⟩).elim
      · norm_num
      · norm_num
      · norm_num
    have ha' := hbound a ha
    have hb' := hbound b hb
    rw [abs_le]
    constructor <;> linarith

namespace Hole1

/-- Product-over-powerset factorization identity. -/
lemma sum_powerset_prod_ite {α : Type*} [DecidableEq α] (U : Finset α) (w₁ w₀ : α → ℝ) :
    ∑ S ∈ U.powerset, ∏ x ∈ U, (if x ∈ S then w₁ x else w₀ x) = ∏ x ∈ U, (w₁ x + w₀ x) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ heq => by
        have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp h₁ h)
        have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp h₂ h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this)]
      have h0 :
          ∑ S ∈ U.powerset, ∏ x ∈ insert a U, (if x ∈ S then w₁ x else w₀ x) =
            w₀ a * ∑ S ∈ U.powerset, ∏ x ∈ U, (if x ∈ S then w₁ x else w₀ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert ha, if_neg haS]
      have h1 :
          ∑ S ∈ U.powerset, ∏ x ∈ insert a U, (if x ∈ insert a S then w₁ x else w₀ x) =
            w₁ a * ∑ S ∈ U.powerset, ∏ x ∈ U, (if x ∈ S then w₁ x else w₀ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a S)]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        simp [Finset.mem_insert, hxa]
      rw [h0, h1, ih, Finset.prod_insert ha]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

/-- Cardinality of the complement filter `U.filter (· ∉ A)` when `A ⊆ U`. -/
lemma card_filter_not_of_subset {α : Type*} [DecidableEq α] {U A : Finset α} (hAU : A ⊆ U) :
    (U.filter (fun x => x ∉ A)).card = U.card - A.card := by
  have hdisj : Disjoint (U.filter (fun x => x ∉ A)) A := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    exact (Finset.mem_filter.mp hx).2 hxA
  have hunion : U.filter (fun x => x ∉ A) ∪ A = U := by
    ext x
    by_cases hxA : x ∈ A
    · simp [hxA, hAU hxA]
    · simp [hxA]
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion] at h
  omega

/-- Grouping a powerset sum of a cardinality function by subset size. -/
lemma sum_powerset_card_fn {α : Type*} [DecidableEq α] (V : Finset α) (g : ℕ → ℝ) :
    ∑ T ∈ V.powerset, g T.card =
      ∑ k ∈ Finset.range (V.card + 1), (V.card.choose k : ℝ) * g k := by
  have hmaps : ∀ T ∈ V.powerset, T.card ∈ Finset.range (V.card + 1) := by
    intro T hT
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : V.powerset.filter (fun T => T.card = k) = V.powersetCard k := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∑ T ∈ V.powersetCard k, g T.card = ∑ _T ∈ V.powersetCard k, g k := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]

/-- Sum of squares is at most the square of the sum for nonnegative terms. -/
lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, (g i) ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, 0 ≤ g i := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg hgs
    have hih := ih hgs
    nlinarith

/-- Completing the square lower bound on `∑ (y p - c)^2`. -/
lemma sum_sub_const_sq_ge {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (y : ι → ℝ) (c : ℝ) :
    (∑ p ∈ I, (y p) ^ 2) - (∑ p ∈ I, y p) ^ 2 / (I.card : ℝ) ≤ ∑ p ∈ I, (y p - c) ^ 2 := by
  have hpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hid :
      ∑ p ∈ I, (y p - c) ^ 2 =
        (∑ p ∈ I, (y p) ^ 2) - (∑ p ∈ I, y p) ^ 2 / (I.card : ℝ) +
          (I.card : ℝ) * (c - (∑ p ∈ I, y p) / (I.card : ℝ)) ^ 2 := by
    have hexp :
        ∑ p ∈ I, (y p - c) ^ 2 =
          (∑ p ∈ I, (y p) ^ 2) - 2 * c * (∑ p ∈ I, y p) + (I.card : ℝ) * c ^ 2 := by
      calc
        ∑ p ∈ I, (y p - c) ^ 2
            = ∑ p ∈ I, ((y p) ^ 2 - 2 * c * y p + c ^ 2) := by
              refine Finset.sum_congr rfl fun p _ => by ring
        _ = (∑ p ∈ I, (y p) ^ 2) - (∑ p ∈ I, 2 * c * y p) + ∑ _p ∈ I, c ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ p ∈ I, (y p) ^ 2) - 2 * c * (∑ p ∈ I, y p) + (I.card : ℝ) * c ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexp]
    have hne : (I.card : ℝ) ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  have hnn : 0 ≤ (I.card : ℝ) * (c - (∑ p ∈ I, y p) / (I.card : ℝ)) ^ 2 := by positivity
  linarith

/-- Closed form for `∑ k < n, C(k, 2) * (1/3)^k`. -/
lemma sum_choose2_one_third (n : ℕ) :
    ∑ k ∈ Finset.range n, (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k =
      3 / 8 - (1 / 3 : ℝ) ^ n * (12 * (n.choose 2 : ℝ) + 6 * (n : ℝ) + 3) / 8 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hchoose : ((n + 1).choose 2 : ℝ) = (n.choose 2 : ℝ) + (n : ℝ) := by
      have hnat : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      exact_mod_cast hnat
    rw [hchoose, pow_succ]
    push_cast
    ring

lemma sum_choose2_one_third_le :
    ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k ≤ 3 / 8 := by
  rw [sum_choose2_one_third]
  have hnn : 0 ≤ (1 / 3 : ℝ) ^ 32 * (12 * ((32 : ℕ).choose 2 : ℝ) + 6 * (32 : ℝ) + 3) / 8 := by
    positivity
  linarith

lemma sum_choose2_one_ninth_ge :
    (1036 : ℝ) / 59049 ≤ ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k := by
  have hsub : ({2, 3, 4, 5} : Finset ℕ) ⊆ Finset.range 32 := by decide
  have hle :
      ∑ k ∈ ({2, 3, 4, 5} : Finset ℕ), (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k ≤
        ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
  have h2 : Nat.choose 2 2 = 1 := by decide
  have h3 : Nat.choose 3 2 = 3 := by decide
  have h4 : Nat.choose 4 2 = 6 := by decide
  have h5 : Nat.choose 5 2 = 10 := by decide
  have heval :
      ∑ k ∈ ({2, 3, 4, 5} : Finset ℕ), (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k = (1036 : ℝ) / 59049 := by
    norm_num [Finset.sum_insert, Finset.sum_singleton, h2, h3, h4, h5]
  linarith

/-- Popoviciu variance bound: if `wins rank S` has spread at most `2` on nonempty `S`, then
`∑ a ∈ S, (wins rank S a - 1024 / S.card)^2 ≤ S.card`. -/
lemma popoviciu_bound (r : Fin 1024 → Fin 32 ≃ Fin 32) {S : Finset (Fin 32)} (hS : S.Nonempty)
    (hbal : ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ 2) :
    ∑ a ∈ S, (wins (fun i y => (r i y).val) S a - (1024 : ℝ) / (S.card : ℝ)) ^ 2 ≤
      (S.card : ℝ) := by
  let rank : Fin 1024 → Fin 32 → ℕ := fun i y => (r i y).val
  have hinj : ∀ i, Function.Injective (rank i) := fun i x y h => (r i).injective (Fin.ext h)
  let hi : ℝ := S.sup' hS (wins rank S)
  let lo : ℝ := S.inf' hS (wins rank S)
  let mid : ℝ := (hi + lo) / 2
  let avg : ℝ := (1024 : ℝ) / (S.card : ℝ)
  obtain ⟨ahi, hahiS, hhi⟩ := Finset.exists_mem_eq_sup' hS (wins rank S)
  obtain ⟨alo, haloS, hlo⟩ := Finset.exists_mem_eq_inf' hS (wins rank S)
  have hspread : hi - lo ≤ 2 := by
    have h := hbal ahi hahiS alo haloS
    rw [abs_le] at h
    dsimp [hi, lo]
    linarith [hhi, hlo, h.2]
  have hmid_le : ∑ a ∈ S, (wins rank S a - mid) ^ 2 ≤ (S.card : ℝ) := by
    calc
      ∑ a ∈ S, (wins rank S a - mid) ^ 2
          ≤ ∑ _a ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h1 : lo ≤ wins rank S a := Finset.inf'_le (wins rank S) ha
            have h2 : wins rank S a ≤ hi := Finset.le_sup' (wins rank S) ha
            have h3 : -1 ≤ wins rank S a - mid := by dsimp [mid]; linarith
            have h4 : wins rank S a - mid ≤ 1 := by dsimp [mid]; linarith
            nlinarith
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_wins : ∑ a ∈ S, wins rank S a = 1024 := by
    simpa [Fintype.card_fin] using sum_wins_eq_card rank hinj hS
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hdecomp :
      ∑ a ∈ S, (wins rank S a - mid) ^ 2 =
        (∑ a ∈ S, (wins rank S a - avg) ^ 2) + (S.card : ℝ) * (avg - mid) ^ 2 := by
    have hstep :
        ∑ a ∈ S, (wins rank S a - mid) ^ 2 =
          (∑ a ∈ S, (wins rank S a - avg) ^ 2) +
            2 * (avg - mid) * (∑ a ∈ S, (wins rank S a - avg)) +
            ∑ _a ∈ S, (avg - mid) ^ 2 := by
      calc
        ∑ a ∈ S, (wins rank S a - mid) ^ 2
            = ∑ a ∈ S, ((wins rank S a - avg) ^ 2 +
                2 * (avg - mid) * (wins rank S a - avg) + (avg - mid) ^ 2) := by
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = (∑ a ∈ S, (wins rank S a - avg) ^ 2) +
              (∑ a ∈ S, 2 * (avg - mid) * (wins rank S a - avg)) +
              ∑ _a ∈ S, (avg - mid) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ a ∈ S, (wins rank S a - avg) ^ 2) +
              2 * (avg - mid) * (∑ a ∈ S, (wins rank S a - avg)) +
              ∑ _a ∈ S, (avg - mid) ^ 2 := by
              rw [← Finset.mul_sum]
    have hzero : ∑ a ∈ S, (wins rank S a - avg) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_wins]
      dsimp [avg]
      field_simp [hcard_ne]
      ring
    rw [hstep, hzero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (S.card : ℝ) * (avg - mid) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  dsimp [rank, avg] at hdecomp hmid_le hnn
  linarith

/-- Product measure `p = 2/3` on subsets of a 31-element set. -/
noncomputable def mu (S' : Finset (Fin 32)) : ℝ :=
  (2 / 3 : ℝ) ^ S'.card * (1 / 3 : ℝ) ^ (31 - S'.card)

/-- Standardized Bernoulli character at `p = 2/3`. -/
noncomputable def Z (b : Fin 32) (S' : Finset (Fin 32)) : ℝ :=
  if b ∈ S' then (1 / 3 : ℝ) else (-2 / 3 : ℝ)

/-- Level-2 Walsh-like character `∏ b ∈ A, Z b S'`. -/
noncomputable def phi (A S' : Finset (Fin 32)) : ℝ :=
  ∏ b ∈ A, Z b S'

/-- Elements ranked strictly ahead of `a` in row `i`. -/
def Bset (r : Fin 1024 → Fin 32 ≃ Fin 32) (i : Fin 1024) (a : Fin 32) : Finset (Fin 32) :=
  ((Finset.univ : Finset (Fin 32)).erase a).filter (fun b => (r i b).val < (r i a).val)

/-- Aggregated level-2 Fourier statistic `y a A`. -/
noncomputable def ystat (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) (A : Finset (Fin 32)) : ℝ :=
  ∑ i : Fin 1024, if A ⊆ Bset r i a then (1 / 3 : ℝ) ^ (Bset r i a).card else 0

/-- Constant inner product of `1024 / (S'.card + 1)` with `phi A`. -/
noncomputable def C_const : ℝ :=
  ∑ j ∈ Finset.range 3, (Nat.choose 2 j : ℝ) *
    ∑ k ∈ Finset.range 30, (Nat.choose 29 k : ℝ) *
      ((2 / 3 : ℝ) ^ (j + k) * (1 / 3 : ℝ) ^ (31 - (j + k)) *
        ((1024 : ℝ) / (((j + k : ℕ) : ℝ) + 1)) *
        ((1 / 3 : ℝ) ^ j * (-2 / 3 : ℝ) ^ (2 - j)))

lemma mu_nonneg (S' : Finset (Fin 32)) : 0 ≤ mu S' := by
  unfold mu
  positivity

lemma mu_eq_prod (a : Fin 32) {S' : Finset (Fin 32)}
    (hS' : S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset) :
    mu S' = ∏ x ∈ (Finset.univ : Finset (Fin 32)).erase a,
      (if x ∈ S' then (2 / 3 : ℝ) else (1 / 3 : ℝ)) := by
  have hsub : S' ⊆ (Finset.univ : Finset (Fin 32)).erase a := Finset.mem_powerset.mp hS'
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : ((Finset.univ : Finset (Fin 32)).erase a).filter (fun x => x ∈ S') = S' := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hx => ⟨hsub hx, hx⟩⟩
  have hcardU : ((Finset.univ : Finset (Fin 32)).erase a).card = 31 := by simp
  have h2 : (((Finset.univ : Finset (Fin 32)).erase a).filter (fun x => x ∉ S')).card =
      31 - S'.card := by
    rw [card_filter_not_of_subset hsub, hcardU]
  rw [h1, h2]
  rfl

lemma sum_mu_eq_one (a : Fin 32) :
    ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset, mu S' = 1 := by
  calc
    ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset, mu S'
        = ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
            ∏ x ∈ (Finset.univ : Finset (Fin 32)).erase a,
              (if x ∈ S' then (2 / 3 : ℝ) else (1 / 3 : ℝ)) :=
          Finset.sum_congr rfl fun S' hS' => mu_eq_prod a hS'
    _ = ∏ _x ∈ (Finset.univ : Finset (Fin 32)).erase a, ((2 / 3 : ℝ) + (1 / 3 : ℝ)) :=
          sum_powerset_prod_ite _ _ _
    _ = 1 := by norm_num

lemma phi_eq_prod_ite (a : Fin 32) {A : Finset (Fin 32)}
    (hA : A ⊆ (Finset.univ : Finset (Fin 32)).erase a) (S' : Finset (Fin 32)) :
    phi A S' = ∏ x ∈ (Finset.univ : Finset (Fin 32)).erase a,
      (if x ∈ A then Z x S' else 1) := by
  unfold phi
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx => ⟨hA hx, hx⟩, fun h => h.2⟩

/-- Orthogonality of level-2 biased characters `phi A`. -/
lemma sum_mu_phi_mul_phi (a : Fin 32) {A₁ A₂ : Finset (Fin 32)}
    (hA₁ : A₁ ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2)
    (hA₂ : A₂ ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2) :
    ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
      mu S' * phi A₁ S' * phi A₂ S' = if A₁ = A₂ then (4 / 81 : ℝ) else 0 := by
  set U := (Finset.univ : Finset (Fin 32)).erase a
  have hsub₁ : A₁ ⊆ U := (Finset.mem_powersetCard.mp hA₁).1
  have hcard₁ : A₁.card = 2 := (Finset.mem_powersetCard.mp hA₁).2
  have hsub₂ : A₂ ⊆ U := (Finset.mem_powersetCard.mp hA₂).1
  have hcard₂ : A₂.card = 2 := (Finset.mem_powersetCard.mp hA₂).2
  let w₁ : Fin 32 → ℝ := fun x =>
    (2 / 3 : ℝ) * (if x ∈ A₁ then (1 / 3 : ℝ) else 1) * (if x ∈ A₂ then (1 / 3 : ℝ) else 1)
  let w₀ : Fin 32 → ℝ := fun x =>
    (1 / 3 : ℝ) * (if x ∈ A₁ then (-2 / 3 : ℝ) else 1) * (if x ∈ A₂ then (-2 / 3 : ℝ) else 1)
  have hterm :
      ∑ S' ∈ U.powerset, mu S' * phi A₁ S' * phi A₂ S' =
        ∑ S' ∈ U.powerset, ∏ x ∈ U, (if x ∈ S' then w₁ x else w₀ x) := by
    refine Finset.sum_congr rfl fun S' hS' => ?_
    rw [mu_eq_prod a hS', phi_eq_prod_ite a hsub₁ S', phi_eq_prod_ite a hsub₂ S']
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    dsimp [w₁, w₀, Z]
    by_cases hxS : x ∈ S' <;> by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂ <;>
      simp [hxS, hx1, hx2]
  rw [hterm, sum_powerset_prod_ite U w₁ w₀]
  by_cases heq : A₁ = A₂
  · subst heq
    rw [if_pos rfl]
    have hfac :
        ∏ x ∈ U, (w₁ x + w₀ x) = ∏ x ∈ U, (if x ∈ A₁ then (2 / 9 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      dsimp [w₁, w₀]
      by_cases hx1 : x ∈ A₁ <;> simp [hx1] <;> norm_num
    rw [hfac, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : U.filter (fun x => x ∈ A₁) = A₁ := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hx => ⟨hsub₁ hx, hx⟩⟩
    rw [hf, hcard₁]
    norm_num
  · rw [if_neg heq]
    have hnot : ¬ (A₁ ⊆ A₂) := fun hsub => heq (Finset.eq_of_subset_of_card_le hsub (by omega))
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨x, hx1, hx2⟩
    refine Finset.prod_eq_zero (hsub₁ hx1) ?_
    dsimp [w₁, w₀]
    simp [hx1, hx2]
    norm_num

/-- Biased level-2 Bessel inequality. -/
lemma bessel_level2 (a : Fin 32) (f : Finset (Fin 32) → ℝ) :
    (81 / 4 : ℝ) *
      ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
        (∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
          mu S' * f S' * phi A S') ^ 2 ≤
      ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset, mu S' * (f S') ^ 2 := by
  set U := (Finset.univ : Finset (Fin 32)).erase a
  set P2 := U.powersetCard 2
  let c : Finset (Fin 32) → ℝ := fun A => ∑ S' ∈ U.powerset, mu S' * f S' * phi A S'
  let G : Finset (Fin 32) → ℝ := fun S' => ∑ A ∈ P2, c A * phi A S'
  have hnn : 0 ≤ ∑ S' ∈ U.powerset, mu S' * (f S' - (81 / 4 : ℝ) * G S') ^ 2 :=
    Finset.sum_nonneg fun S' _ => mul_nonneg (mu_nonneg S') (sq_nonneg _)
  have hexp :
      ∑ S' ∈ U.powerset, mu S' * (f S' - (81 / 4 : ℝ) * G S') ^ 2 =
        (∑ S' ∈ U.powerset, mu S' * (f S') ^ 2) -
          2 * (81 / 4 : ℝ) * (∑ S' ∈ U.powerset, mu S' * f S' * G S') +
          (81 / 4 : ℝ) ^ 2 * (∑ S' ∈ U.powerset, mu S' * (G S') ^ 2) := by
    calc
      ∑ S' ∈ U.powerset, mu S' * (f S' - (81 / 4 : ℝ) * G S') ^ 2
          = ∑ S' ∈ U.powerset,
              (mu S' * (f S') ^ 2 - 2 * (81 / 4 : ℝ) * (mu S' * f S' * G S') +
                (81 / 4 : ℝ) ^ 2 * (mu S' * (G S') ^ 2)) := by
            refine Finset.sum_congr rfl fun S' _ => by ring
      _ = (∑ S' ∈ U.powerset, mu S' * (f S') ^ 2) -
            (∑ S' ∈ U.powerset, 2 * (81 / 4 : ℝ) * (mu S' * f S' * G S')) +
            (∑ S' ∈ U.powerset, (81 / 4 : ℝ) ^ 2 * (mu S' * (G S') ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ S' ∈ U.powerset, mu S' * (f S') ^ 2) -
            2 * (81 / 4 : ℝ) * (∑ S' ∈ U.powerset, mu S' * f S' * G S') +
            (81 / 4 : ℝ) ^ 2 * (∑ S' ∈ U.powerset, mu S' * (G S') ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hcross : ∑ S' ∈ U.powerset, mu S' * f S' * G S' = ∑ A ∈ P2, (c A) ^ 2 := by
    calc
      ∑ S' ∈ U.powerset, mu S' * f S' * G S'
          = ∑ S' ∈ U.powerset, ∑ A ∈ P2, c A * (mu S' * f S' * phi A S') := by
            refine Finset.sum_congr rfl fun S' _ => ?_
            dsimp [G]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by ring
      _ = ∑ A ∈ P2, ∑ S' ∈ U.powerset, c A * (mu S' * f S' * phi A S') := Finset.sum_comm
      _ = ∑ A ∈ P2, (c A) ^ 2 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.mul_sum]
            dsimp [c]
            ring
  have hsq : ∑ S' ∈ U.powerset, mu S' * (G S') ^ 2 = (4 / 81 : ℝ) * ∑ A ∈ P2, (c A) ^ 2 := by
    calc
      ∑ S' ∈ U.powerset, mu S' * (G S') ^ 2
          = ∑ S' ∈ U.powerset, ∑ A₁ ∈ P2, ∑ A₂ ∈ P2,
              c A₁ * c A₂ * (mu S' * phi A₁ S' * phi A₂ S') := by
            refine Finset.sum_congr rfl fun S' _ => ?_
            dsimp [G]
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A₂ _ => by ring
      _ = ∑ A₁ ∈ P2, ∑ S' ∈ U.powerset, ∑ A₂ ∈ P2,
            c A₁ * c A₂ * (mu S' * phi A₁ S' * phi A₂ S') := Finset.sum_comm
      _ = ∑ A₁ ∈ P2, ∑ A₂ ∈ P2, ∑ S' ∈ U.powerset,
            c A₁ * c A₂ * (mu S' * phi A₁ S' * phi A₂ S') := by
            refine Finset.sum_congr rfl fun A₁ _ => Finset.sum_comm
      _ = ∑ A₁ ∈ P2, ∑ A₂ ∈ P2,
            c A₁ * c A₂ * (if A₁ = A₂ then (4 / 81 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun A₁ hA₁ => Finset.sum_congr rfl fun A₂ hA₂ => ?_
            rw [← Finset.mul_sum, sum_mu_phi_mul_phi a hA₁ hA₂]
      _ = ∑ A₁ ∈ P2, (4 / 81 : ℝ) * (c A₁) ^ 2 := by
            refine Finset.sum_congr rfl fun A₁ hA₁ => ?_
            rw [Finset.sum_eq_single A₁]
            · rw [if_pos rfl]; ring
            · intro A₂ _ hne; rw [if_neg hne.symm, mul_zero]
            · intro hnot; exact (hnot hA₁).elim
      _ = (4 / 81 : ℝ) * ∑ A ∈ P2, (c A) ^ 2 := by rw [← Finset.mul_sum]
  rw [hexp, hcross, hsq] at hnn
  linarith

/-- Inner product of `1_{Disjoint S' B}` with `phi A`. -/
lemma sum_mu_disjoint_phi (a : Fin 32) {B A : Finset (Fin 32)}
    (hB : B ⊆ (Finset.univ : Finset (Fin 32)).erase a)
    (hA : A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2) :
    ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
      mu S' * (if Disjoint S' B then (1 : ℝ) else 0) * phi A S' =
        if A ⊆ B then (4 / 9 : ℝ) * (1 / 3 : ℝ) ^ B.card else 0 := by
  set U := (Finset.univ : Finset (Fin 32)).erase a
  have hsubA : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
  have hcardA : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
  let w₁ : Fin 32 → ℝ := fun x =>
    (2 / 3 : ℝ) * (if x ∈ B then (0 : ℝ) else 1) * (if x ∈ A then (1 / 3 : ℝ) else 1)
  let w₀ : Fin 32 → ℝ := fun x =>
    (1 / 3 : ℝ) * (if x ∈ A then (-2 / 3 : ℝ) else 1)
  have hdisj_prod : ∀ S' ∈ U.powerset,
      (if Disjoint S' B then (1 : ℝ) else 0) =
        ∏ x ∈ U, (if x ∈ S' then (if x ∈ B then (0 : ℝ) else 1) else 1) := by
    intro S' hS'
    have hsubS' : S' ⊆ U := Finset.mem_powerset.mp hS'
    by_cases hd : Disjoint S' B
    · rw [if_pos hd]
      symm
      refine Finset.prod_eq_one fun x _ => ?_
      by_cases hxS : x ∈ S'
      · have hxB : x ∉ B := Finset.disjoint_left.mp hd hxS
        simp [hxS, hxB]
      · simp [hxS]
    · rw [if_neg hd]
      symm
      rw [Finset.not_disjoint_iff] at hd
      rcases hd with ⟨x, hxS, hxB⟩
      refine Finset.prod_eq_zero (hsubS' hxS) ?_
      simp [hxS, hxB]
  have hterm :
      ∑ S' ∈ U.powerset, mu S' * (if Disjoint S' B then (1 : ℝ) else 0) * phi A S' =
        ∑ S' ∈ U.powerset, ∏ x ∈ U, (if x ∈ S' then w₁ x else w₀ x) := by
    refine Finset.sum_congr rfl fun S' hS' => ?_
    rw [mu_eq_prod a hS', hdisj_prod S' hS', phi_eq_prod_ite a hsubA S']
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    dsimp [w₁, w₀, Z]
    by_cases hxS : x ∈ S' <;> by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;>
      simp [hxS, hxB, hxA]
  rw [hterm, sum_powerset_prod_ite U w₁ w₀]
  by_cases hAB : A ⊆ B
  · rw [if_pos hAB]
    have hfac :
        ∏ x ∈ U, (w₁ x + w₀ x) =
          ∏ x ∈ U, (if x ∈ B then (if x ∈ A then (-2 / 9 : ℝ) else (1 / 3 : ℝ)) else 1) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      dsimp [w₁, w₀]
      by_cases hxB : x ∈ B
      · by_cases hxA : x ∈ A
        · simp [hxB, hxA]; norm_num
        · simp [hxB, hxA]
      · have hxA : x ∉ A := fun h => hxB (hAB h)
        simp [hxB, hxA]
        norm_num
    rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hUB : U.filter (fun x => x ∈ B) = B := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hx => ⟨hB hx, hx⟩⟩
    rw [hUB, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hBA : B.filter (fun x => x ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hx => ⟨hAB hx, hx⟩⟩
    have hBge : 2 ≤ B.card := by
      have := Finset.card_le_card hAB
      omega
    have hneg_card : (B.filter (fun x => x ∉ A)).card = B.card - 2 := by
      rw [card_filter_not_of_subset hAB, hcardA]
    rw [hBA, hcardA, hneg_card]
    have hpow : (1 / 3 : ℝ) ^ B.card = (1 / 3 : ℝ) ^ 2 * (1 / 3 : ℝ) ^ (B.card - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  · rw [if_neg hAB]
    rw [Finset.not_subset] at hAB
    rcases hAB with ⟨x, hxA, hxB⟩
    refine Finset.prod_eq_zero (hsubA hxA) ?_
    dsimp [w₁, w₀]
    simp [hxA, hxB]
    norm_num

/-- Inner product of `wins rank (insert a S') a` with `phi A`. -/
lemma sum_mu_wins_phi (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) {A : Finset (Fin 32)}
    (hA : A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2) :
    ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
      mu S' * wins (fun i y => (r i y).val) (insert a S') a * phi A S' =
        (4 / 9 : ℝ) * ystat r a A := by
  set U := (Finset.univ : Finset (Fin 32)).erase a
  have hwin_eq : ∀ S' ∈ U.powerset,
      wins (fun i y => (r i y).val) (insert a S') a =
        ∑ i : Fin 1024, if Disjoint S' (Bset r i a) then (1 : ℝ) else 0 := by
    intro S' hS'
    have hsubS' : S' ⊆ U := Finset.mem_powerset.mp hS'
    have haS' : a ∉ S' := fun h => (Finset.mem_erase.mp (hsubS' h)).1 rfl
    unfold wins
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.erase_insert haS']
    have hiff : (∀ b ∈ S', (r i a).val < (r i b).val) ↔ Disjoint S' (Bset r i a) := by
      rw [Finset.disjoint_left]
      constructor
      · intro h b hbS hbB
        have h1 := h b hbS
        have h2 := (Finset.mem_filter.mp hbB).2
        omega
      · intro hd b hbS
        have hbU : b ∈ U := hsubS' hbS
        have hba : b ≠ a := (Finset.mem_erase.mp hbU).1
        have hnotB : b ∉ Bset r i a := hd hbS
        have hnotlt : ¬ ((r i b).val < (r i a).val) := fun hlt =>
          hnotB (Finset.mem_filter.mpr ⟨hbU, hlt⟩)
        have hne : (r i a).val ≠ (r i b).val := fun h => hba ((r i).injective (Fin.ext h)).symm
        omega
    simp only [hiff]
  calc
    ∑ S' ∈ U.powerset, mu S' * wins (fun i y => (r i y).val) (insert a S') a * phi A S'
        = ∑ S' ∈ U.powerset, ∑ i : Fin 1024,
            mu S' * (if Disjoint S' (Bset r i a) then (1 : ℝ) else 0) * phi A S' := by
          refine Finset.sum_congr rfl fun S' hS' => ?_
          rw [hwin_eq S' hS', Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin 1024, ∑ S' ∈ U.powerset,
          mu S' * (if Disjoint S' (Bset r i a) then (1 : ℝ) else 0) * phi A S' :=
          Finset.sum_comm
    _ = ∑ i : Fin 1024,
          if A ⊆ Bset r i a then (4 / 9 : ℝ) * (1 / 3 : ℝ) ^ (Bset r i a).card else 0 := by
          refine Finset.sum_congr rfl fun i _ =>
            sum_mu_disjoint_phi a (Finset.filter_subset _ _) hA
    _ = (4 / 9 : ℝ) * ystat r a A := by
          unfold ystat
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring

/-- Inner product of `1024 / (S'.card + 1)` with `phi A` equals `C_const` independent of `a, A`. -/
lemma sum_mu_avg_phi (a : Fin 32) {A : Finset (Fin 32)}
    (hA : A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2) :
    ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
      mu S' * ((1024 : ℝ) / ((S'.card : ℝ) + 1)) * phi A S' = C_const := by
  set U := (Finset.univ : Finset (Fin 32)).erase a
  have hsubA : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
  have hcardA : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
  have hcardU : U.card = 31 := by simp [U]
  have hcardUA : (U \ A).card = 29 := by
    have hdisj : Disjoint (U \ A) A := Finset.sdiff_disjoint
    have hunion : (U \ A) ∪ A = U := Finset.sdiff_union_of_subset hsubA
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcardU, hcardA] at h
    omega
  let F : ℕ → ℕ → ℝ := fun j k =>
    (2 / 3 : ℝ) ^ (j + k) * (1 / 3 : ℝ) ^ (31 - (j + k)) *
      ((1024 : ℝ) / (((j + k : ℕ) : ℝ) + 1)) *
      ((1 / 3 : ℝ) ^ j * (-2 / 3 : ℝ) ^ (2 - j))
  have hbij :
      ∑ p ∈ A.powerset ×ˢ (U \ A).powerset, F p.1.card p.2.card =
        ∑ S' ∈ U.powerset, mu S' * ((1024 : ℝ) / ((S'.card : ℝ) + 1)) * phi A S' := by
    refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset (hp.1.trans hsubA) (hp.2.trans Finset.sdiff_subset)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        ext x
        have hmem := congrArg (fun S => x ∈ S) heq
        simp only [Finset.mem_union] at hmem
        constructor
        · intro hx
          have hxA : x ∈ A := hp₁.1 hx
          rcases hmem.mp (Or.inl hx) with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp (hp₂.2 h)).2 hxA).elim
        · intro hx
          have hxA : x ∈ A := hp₂.1 hx
          rcases hmem.mpr (Or.inl hx) with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp (hp₁.2 h)).2 hxA).elim
      have h2 : p₁.2 = p₂.2 := by
        ext x
        have hmem := congrArg (fun S => x ∈ S) heq
        simp only [Finset.mem_union] at hmem
        constructor
        · intro hx
          have hxnotA : x ∉ A := (Finset.mem_sdiff.mp (hp₁.2 hx)).2
          rcases hmem.mp (Or.inr hx) with h | h
          · exact (hxnotA (hp₂.1 h)).elim
          · exact h
        · intro hx
          have hxnotA : x ∉ A := (Finset.mem_sdiff.mp (hp₂.2 hx)).2
          rcases hmem.mpr (Or.inr hx) with h | h
          · exact (hxnotA (hp₁.1 h)).elim
          · exact h
      exact Prod.ext h1 h2
    · intro S' hS'
      have hsubS' : S' ⊆ U := Finset.mem_powerset.mp hS'
      refine ⟨(S' ∩ A, S' \ A), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        refine ⟨Finset.inter_subset_right, ?_⟩
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hsubS' hx.1, hx.2⟩
      · ext x
        by_cases hxA : x ∈ A <;> simp [hxA]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (hp.2 hx2)).2 (hp.1 hx1)
      have hcard_union : (p.1 ∪ p.2).card = p.1.card + p.2.card :=
        Finset.card_union_of_disjoint hdisj
      have hphi : phi A (p.1 ∪ p.2) = (1 / 3 : ℝ) ^ p.1.card * (-2 / 3 : ℝ) ^ (2 - p.1.card) := by
        unfold phi Z
        have hcongr :
            ∏ b ∈ A, (if b ∈ p.1 ∪ p.2 then (1 / 3 : ℝ) else (-2 / 3 : ℝ)) =
              ∏ b ∈ A, (if b ∈ p.1 then (1 / 3 : ℝ) else (-2 / 3 : ℝ)) := by
          refine Finset.prod_congr rfl fun b hbA => ?_
          have hb2 : b ∉ p.2 := fun hb2 => (Finset.mem_sdiff.mp (hp.2 hb2)).2 hbA
          simp [Finset.mem_union, hb2]
        rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hf1 : A.filter (fun b => b ∈ p.1) = p.1 := by
          ext b
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hb => ⟨hp.1 hb, hb⟩⟩
        have hf2 : (A.filter (fun b => b ∉ p.1)).card = 2 - p.1.card := by
          rw [card_filter_not_of_subset hp.1, hcardA]
        rw [hf1, hf2]
      dsimp [F, mu]
      rw [hcard_union, hphi]
  rw [← hbij, Finset.sum_product]
  calc
    ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ (U \ A).powerset, F S₁.card S₂.card
        = ∑ S₁ ∈ A.powerset,
            ∑ k ∈ Finset.range ((U \ A).card + 1),
              ((U \ A).card.choose k : ℝ) * F S₁.card k := by
          refine Finset.sum_congr rfl fun S₁ _ => sum_powerset_card_fn (U \ A) (F S₁.card)
    _ = ∑ j ∈ Finset.range (A.card + 1), (A.card.choose j : ℝ) *
          ∑ k ∈ Finset.range ((U \ A).card + 1),
            ((U \ A).card.choose k : ℝ) * F j k :=
          sum_powerset_card_fn A (fun j =>
            ∑ k ∈ Finset.range ((U \ A).card + 1), ((U \ A).card.choose k : ℝ) * F j k)
    _ = C_const := by
          rw [hcardA, hcardUA]
          rfl

/-- Cardinality of `Bset r i a` equals `(r i a).val`. -/
lemma card_Bset (r : Fin 1024 → Fin 32 ≃ Fin 32) (i : Fin 1024) (a : Fin 32) :
    (Bset r i a).card = (r i a).val := by
  have hEq :
      Bset r i a = Finset.univ.filter (fun b : Fin 32 => (r i b).val < (r i a).val) := by
    ext b
    unfold Bset
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro hlt
      refine ⟨?_, hlt⟩
      intro hba
      subst hba
      omega
  rw [hEq]
  have hbij :
      (Finset.univ.filter (fun b : Fin 32 => (r i b).val < (r i a).val)).card =
        (Finset.range (r i a).val).card := by
    refine Finset.card_bij (fun b _ => (r i b).val) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ heq
      exact (r i).injective (Fin.ext heq)
    · intro k hk
      rw [Finset.mem_range] at hk
      have hk32 : k < 32 := lt_trans hk (r i a).isLt
      refine ⟨(r i).symm ⟨k, hk32⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply, true_and]
        exact hk
      · simp
  rw [hbij, Finset.card_range]

/-- Bijection between pairs `(a, S')` (`a ∈ U, S' ⊆ U.erase a`) and `(S, a)` (`S ⊆ U, S ≠ ∅, a ∈ S`). -/
lemma sum_pair_insert_eq {α : Type*} [DecidableEq α] (U : Finset α)
    (f : α → Finset α → ℝ) (g : Finset α → α → ℝ)
    (hfg : ∀ a ∈ U, ∀ S' ∈ (U.erase a).powerset, f a S' = g (insert a S') a) :
    ∑ a ∈ U, ∑ S' ∈ (U.erase a).powerset, f a S' =
      ∑ S ∈ U.powerset.filter Finset.Nonempty, ∑ a ∈ S, g S a := by
  let T1 : Finset (Σ _a : α, Finset α) :=
    U.sigma (fun a : α => (U.erase a).powerset)
  let T2 : Finset (Σ _S : Finset α, α) :=
    (U.powerset.filter Finset.Nonempty).sigma (fun S => S)
  have h1 : ∑ p ∈ T1, f p.1 p.2 =
      ∑ a ∈ U, ∑ S' ∈ (U.erase a).powerset, f a S' :=
    Finset.sum_sigma _ _ _
  have h2 : ∑ q ∈ T2, g q.1 q.2 =
      ∑ S ∈ U.powerset.filter Finset.Nonempty, ∑ a ∈ S, g S a :=
    Finset.sum_sigma _ _ _
  rw [← h1, ← h2]
  refine Finset.sum_bij (fun p _ => (⟨insert p.1 p.2, p.1⟩ : Σ _S : Finset α, α))
    ?_ ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨a, S'⟩
    simp only [T1, T2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    refine ⟨⟨?_, ⟨a, Finset.mem_insert_self a S'⟩⟩, Finset.mem_insert_self a S'⟩
    exact Finset.insert_subset hp.1 (hp.2.trans (Finset.erase_subset a U))
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨a₁, S₁⟩
    rcases p₂ with ⟨a₂, S₂⟩
    simp only [T1, Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    have ha₁ : a₁ ∉ S₁ := fun h => (Finset.mem_erase.mp (hp₁.2 h)).1 rfl
    have ha₂ : a₂ ∉ S₂ := fun h => (Finset.mem_erase.mp (hp₂.2 h)).1 rfl
    have hS : insert a₁ S₁ = insert a₂ S₂ := congrArg Sigma.fst heq
    have ha : a₁ = a₂ := by simpa using congrArg Sigma.snd heq
    subst ha
    have hS' : S₁ = S₂ := by
      have := congrArg (fun S => S.erase a₁) hS
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    subst hS'
    rfl
  · intro q hq
    rcases q with ⟨S, a⟩
    simp only [T2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq
    refine ⟨⟨a, S.erase a⟩, ?_, ?_⟩
    · simp only [T1, Finset.mem_sigma, Finset.mem_powerset]
      refine ⟨hq.1.1 hq.2, ?_⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hq.1.1 (Finset.mem_of_mem_erase hx)⟩
    · simp [Finset.insert_erase hq.2]
  · intro p hp
    rcases p with ⟨a, S'⟩
    simp only [T1, Finset.mem_sigma] at hp
    exact hfg a hp.1 S' hp.2

/-- Reweighted variance upper bound `L ≤ 32` under `¬ violation r 1 2`. -/
lemma reweighted_variance_le (r : Fin 1024 → Fin 32 ≃ Fin 32)
    (hbal : ∀ S : Finset (Fin 32), ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ 2) :
    ∑ a : Fin 32, ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
      mu S' * (wins (fun i y => (r i y).val) (insert a S') a -
        (1024 : ℝ) / ((S'.card : ℝ) + 1)) ^ 2 ≤ 32 := by
  have hL :
      ∑ a : Fin 32, ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
        mu S' * (wins (fun i y => (r i y).val) (insert a S') a -
          (1024 : ℝ) / ((S'.card : ℝ) + 1)) ^ 2 =
        ∑ S ∈ (Finset.univ : Finset (Fin 32)).powerset.filter Finset.Nonempty,
          (2 / 3 : ℝ) ^ (S.card - 1) * (1 / 3 : ℝ) ^ (32 - S.card) *
            ∑ a ∈ S, (wins (fun i y => (r i y).val) S a - (1024 : ℝ) / (S.card : ℝ)) ^ 2 := by
    rw [sum_pair_insert_eq (Finset.univ : Finset (Fin 32)) _ (fun S a =>
      (2 / 3 : ℝ) ^ (S.card - 1) * (1 / 3 : ℝ) ^ (32 - S.card) *
        (wins (fun i y => (r i y).val) S a - (1024 : ℝ) / (S.card : ℝ)) ^ 2)]
    · refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    · intro a _ S' hS'
      have hsub : S' ⊆ (Finset.univ : Finset (Fin 32)).erase a := Finset.mem_powerset.mp hS'
      have haS' : a ∉ S' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      have hcard : (insert a S').card = S'.card + 1 := Finset.card_insert_of_notMem haS'
      unfold mu
      rw [hcard]
      have h1 : S'.card + 1 - 1 = S'.card := by omega
      have h2 : 32 - (S'.card + 1) = 31 - S'.card := by omega
      rw [h1, h2]
      push_cast
      rfl
  have hR :
      ∑ S ∈ (Finset.univ : Finset (Fin 32)).powerset.filter Finset.Nonempty,
        (2 / 3 : ℝ) ^ (S.card - 1) * (1 / 3 : ℝ) ^ (32 - S.card) * (S.card : ℝ) = 32 := by
    have h1 :
        ∑ a : Fin 32, ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset, mu S' =
          ∑ S ∈ (Finset.univ : Finset (Fin 32)).powerset.filter Finset.Nonempty,
            ∑ _a ∈ S, (2 / 3 : ℝ) ^ (S.card - 1) * (1 / 3 : ℝ) ^ (32 - S.card) := by
      refine sum_pair_insert_eq (Finset.univ : Finset (Fin 32)) _ _ fun a _ S' hS' => ?_
      have hsub : S' ⊆ (Finset.univ : Finset (Fin 32)).erase a := Finset.mem_powerset.mp hS'
      have haS' : a ∉ S' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      have hcard : (insert a S').card = S'.card + 1 := Finset.card_insert_of_notMem haS'
      unfold mu
      rw [hcard]
      have h3 : S'.card + 1 - 1 = S'.card := by omega
      have h4 : 32 - (S'.card + 1) = 31 - S'.card := by omega
      rw [h3, h4]
    have h2 :
        ∑ S ∈ (Finset.univ : Finset (Fin 32)).powerset.filter Finset.Nonempty,
          (2 / 3 : ℝ) ^ (S.card - 1) * (1 / 3 : ℝ) ^ (32 - S.card) * (S.card : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin 32)).powerset.filter Finset.Nonempty,
          ∑ _a ∈ S, (2 / 3 : ℝ) ^ (S.card - 1) * (1 / 3 : ℝ) ^ (32 - S.card) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h2, ← h1]
    have h3 : ∑ a : Fin 32, ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset, mu S' =
        ∑ _a : Fin 32, (1 : ℝ) :=
      Finset.sum_congr rfl fun a _ => sum_mu_eq_one a
    rw [h3]
    norm_num
  rw [hL, ← hR]
  refine Finset.sum_le_sum fun S hS => ?_
  have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
  refine mul_le_mul_of_nonneg_left (popoviciu_bound r hSne (hbal S)) ?_
  positivity

/-- Exact formula for `∑ a, ∑ A, y a A`. -/
lemma sum_ystat (r : Fin 1024 → Fin 32 ≃ Fin 32) :
    ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2, ystat r a A =
      1024 * ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k := by
  calc
    ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2, ystat r a A
        = ∑ a : Fin 32, ∑ i : Fin 1024,
            ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
              if A ⊆ Bset r i a then (1 / 3 : ℝ) ^ (Bset r i a).card else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold ystat
          exact Finset.sum_comm
    _ = ∑ i : Fin 1024, ∑ a : Fin 32,
          ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
            if A ⊆ Bset r i a then (1 / 3 : ℝ) ^ (Bset r i a).card else 0 :=
          Finset.sum_comm
    _ = ∑ i : Fin 1024, ∑ a : Fin 32,
          (((r i a).val).choose 2 : ℝ) * (1 / 3 : ℝ) ^ (r i a).val := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter]
          have hfilt :
              (((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2).filter
                (fun A => A ⊆ Bset r i a) = (Bset r i a).powersetCard 2 := by
            ext A
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun h => ⟨h.2, h.1.2⟩,
              fun h => ⟨⟨h.1.trans (Finset.filter_subset _ _), h.2⟩, h.1⟩⟩
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, card_Bset r i a]
    _ = ∑ _i : Fin 1024, ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Equiv.sum_comp (r i) (fun k : Fin 32 => (k.val.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k.val)]
          exact Fin.sum_univ_eq_sum_range (fun k => (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k) 32
    _ = 1024 * ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num

/-- Lower bound for `∑ a, ∑ A, (y a A)^2`. -/
lemma sum_ystat_sq_ge (r : Fin 1024 → Fin 32 ≃ Fin 32) :
    1024 * ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k ≤
      ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
        (ystat r a A) ^ 2 := by
  have hstep1 :
      ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
        ∑ i : Fin 1024, (if A ⊆ Bset r i a then (1 / 9 : ℝ) ^ (Bset r i a).card else 0) ≤
        ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
          (ystat r a A) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun A _ => ?_
    unfold ystat
    have hsq := sum_sq_le_sq_sum Finset.univ
      (fun i : Fin 1024 => if A ⊆ Bset r i a then (1 / 3 : ℝ) ^ (Bset r i a).card else 0)
      (fun i _ => by split_ifs <;> positivity)
    refine le_trans ?_ hsq
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs
    · rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    · norm_num
  have hstep2 :
      ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
        ∑ i : Fin 1024, (if A ⊆ Bset r i a then (1 / 9 : ℝ) ^ (Bset r i a).card else 0) =
        1024 * ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k := by
    calc
      ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
          ∑ i : Fin 1024, (if A ⊆ Bset r i a then (1 / 9 : ℝ) ^ (Bset r i a).card else 0)
          = ∑ a : Fin 32, ∑ i : Fin 1024,
              ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
                if A ⊆ Bset r i a then (1 / 9 : ℝ) ^ (Bset r i a).card else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin 1024, ∑ a : Fin 32,
            ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
              if A ⊆ Bset r i a then (1 / 9 : ℝ) ^ (Bset r i a).card else 0 :=
            Finset.sum_comm
      _ = ∑ i : Fin 1024, ∑ a : Fin 32,
            (((r i a).val).choose 2 : ℝ) * (1 / 9 : ℝ) ^ (r i a).val := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter]
            have hfilt :
                (((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2).filter
                  (fun A => A ⊆ Bset r i a) = (Bset r i a).powersetCard 2 := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨fun h => ⟨h.2, h.1.2⟩,
                fun h => ⟨⟨h.1.trans (Finset.filter_subset _ _), h.2⟩, h.1⟩⟩
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, card_Bset r i a]
      _ = ∑ _i : Fin 1024, ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Equiv.sum_comp (r i) (fun k : Fin 32 => (k.val.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k.val)]
            exact Fin.sum_univ_eq_sum_range (fun k => (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k) 32
      _ = 1024 * ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 9 : ℝ) ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
  linarith

end Hole1

lemma hole_violation_1_2 (r : Fin 1024 → Fin 32 ≃ Fin 32) : violation r 1 2 := by
  by_contra hnot
  have hbal : ∀ S : Finset (Fin 32), ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ 2 := by
    intro S a ha b hb
    by_contra hgt
    exact hnot ⟨S, (Finset.Nonempty.card_pos ⟨a, ha⟩), a, ha, b, hb, lt_of_not_ge hgt⟩
  have hL_le :
      ∑ a : Fin 32, ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
        Hole1.mu S' * (wins (fun i y => (r i y).val) (insert a S') a -
          (1024 : ℝ) / ((S'.card : ℝ) + 1)) ^ 2 ≤ 32 :=
    Hole1.reweighted_variance_le r hbal
  have hBessel :
      4 * ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
        (Hole1.ystat r a A - (9 / 4 : ℝ) * Hole1.C_const) ^ 2 ≤
      ∑ a : Fin 32, ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
        Hole1.mu S' * (wins (fun i y => (r i y).val) (insert a S') a -
          (1024 : ℝ) / ((S'.card : ℝ) + 1)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    let f : Finset (Fin 32) → ℝ := fun S' =>
      wins (fun i y => (r i y).val) (insert a S') a - (1024 : ℝ) / ((S'.card : ℝ) + 1)
    have hb := Hole1.bessel_level2 a f
    refine le_trans (le_of_eq ?_) hb
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hcoeff :
        ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
          Hole1.mu S' * f S' * Hole1.phi A S' =
            (4 / 9 : ℝ) * Hole1.ystat r a A - Hole1.C_const := by
      have hsplit :
          ∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
            Hole1.mu S' * f S' * Hole1.phi A S' =
          (∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
            Hole1.mu S' * wins (fun i y => (r i y).val) (insert a S') a * Hole1.phi A S') -
          (∑ S' ∈ ((Finset.univ : Finset (Fin 32)).erase a).powerset,
            Hole1.mu S' * ((1024 : ℝ) / ((S'.card : ℝ) + 1)) * Hole1.phi A S') := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S' _ => ?_
        dsimp [f]
        ring
      rw [hsplit, Hole1.sum_mu_wins_phi r a hA, Hole1.sum_mu_avg_phi a hA]
    rw [hcoeff]
    ring
  let I : Finset (Σ _a : Fin 32, Finset (Fin 32)) :=
    Finset.univ.sigma (fun a : Fin 32 => ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2)
  have hI_card : I.card = 14880 := by
    rw [Finset.card_sigma]
    have hinner : ∀ a : Fin 32,
        (((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2).card = 465 := by
      intro a
      rw [Finset.card_powersetCard]
      have hc : ((Finset.univ : Finset (Fin 32)).erase a).card = 31 := by simp
      rw [hc]
      decide
    simp [hinner]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hcs := Hole1.sum_sub_const_sq_ge I hI_ne (fun p => Hole1.ystat r p.1 p.2)
    ((9 / 4 : ℝ) * Hole1.C_const)
  rw [hI_card] at hcs
  have hsum_I_sub :
      ∑ p ∈ I, (Hole1.ystat r p.1 p.2 - (9 / 4 : ℝ) * Hole1.C_const) ^ 2 =
        ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
          (Hole1.ystat r a A - (9 / 4 : ℝ) * Hole1.C_const) ^ 2 :=
    Finset.sum_sigma _ _ _
  have hsum_I_1 :
      ∑ p ∈ I, Hole1.ystat r p.1 p.2 =
        ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
          Hole1.ystat r a A :=
    Finset.sum_sigma _ _ _
  have hsum_I_2 :
      ∑ p ∈ I, (Hole1.ystat r p.1 p.2) ^ 2 =
        ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
          (Hole1.ystat r a A) ^ 2 :=
    Finset.sum_sigma _ _ _
  rw [hsum_I_sub, hsum_I_1, hsum_I_2] at hcs
  set S1 : ℝ := ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
      Hole1.ystat r a A
  set S2 : ℝ := ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
      (Hole1.ystat r a A) ^ 2
  set Sdiff : ℝ := ∑ a : Fin 32, ∑ A ∈ ((Finset.univ : Finset (Fin 32)).erase a).powersetCard 2,
      (Hole1.ystat r a A - (9 / 4 : ℝ) * Hole1.C_const) ^ 2
  have hS1_eq : S1 = 1024 * ∑ k ∈ Finset.range 32, (k.choose 2 : ℝ) * (1 / 3 : ℝ) ^ k :=
    Hole1.sum_ystat r
  have hS1_nn : 0 ≤ S1 := by
    rw [hS1_eq]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)
  have hS1_le : S1 ≤ 384 := by
    rw [hS1_eq]
    linarith [Hole1.sum_choose2_one_third_le]
  have hS1_sq_le : S1 ^ 2 ≤ 384 ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self hS1_nn hS1_le
  have hS2_ge : 1024 * ((1036 : ℝ) / 59049) ≤ S2 := by
    linarith [Hole1.sum_ystat_sq_ge r, Hole1.sum_choose2_one_ninth_ge]
  have h4Sdiff_le : 4 * Sdiff ≤ 32 := le_trans hBessel hL_le
  have hcs' : S2 - S1 ^ 2 / (14880 : ℝ) ≤ Sdiff := by
    simpa using hcs
  linarith

namespace Hole2

/-- Ranking function induced by a table of permutations. -/
def rank (r : Fin 1024 → Fin 32 ≃ Fin 32) (i : Fin 1024) (y : Fin 32) : ℕ :=
  (r i y).val

lemma rank_injective (r : Fin 1024 → Fin 32 ≃ Fin 32) (i : Fin 1024) :
    Function.Injective (rank r i) := by
  intro a b hab
  exact (r i).injective (Fin.ext hab)

/-- Set of rows where bucket `a` wins among the alive buckets `S`. -/
def winSet (r : Fin 1024 → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (a : Fin 32) :
    Finset (Fin 1024) :=
  Finset.univ.filter fun i => ∀ b ∈ S.erase a, rank r i a < rank r i b

lemma winsNat_eq_card_winSet (r : Fin 1024 → Fin 32 ≃ Fin 32)
    (S : Finset (Fin 32)) (a : Fin 32) :
    winsNat (rank r) S a = (winSet r S a).card := by
  classical
  unfold winsNat winSet
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- Rows where `w` is ranked 0. -/
def pos0 (r : Fin 1024 → Fin 32 ≃ Fin 32) (w : Fin 32) : Finset (Fin 1024) :=
  Finset.univ.filter fun i => rank r i w = 0

/-- Rows where `x` is ranked 0 and `w` is ranked 1. -/
def pos01 (r : Fin 1024 → Fin 32 ≃ Fin 32) (x w : Fin 32) : Finset (Fin 1024) :=
  Finset.univ.filter fun i => rank r i x = 0 ∧ rank r i w = 1

/-- Rows where `{x, y}` occupy ranks `{0, 1}` and `w` is ranked 2. -/
def pos012 (r : Fin 1024 → Fin 32 ≃ Fin 32) (x y w : Fin 32) : Finset (Fin 1024) :=
  Finset.univ.filter fun i =>
    ((rank r i x = 0 ∧ rank r i y = 1) ∨ (rank r i x = 1 ∧ rank r i y = 0)) ∧ rank r i w = 2

lemma winsNat_le_add_one {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    {S : Finset (Fin 32)} (hS : 29 ≤ S.card) {a b : Fin 32} (ha : a ∈ S) (hb : b ∈ S) :
    winsNat (rank r) S a ≤ winsNat (rank r) S b + 1 := by
  have h := hbal S hS a ha b hb
  rw [wins_eq_nat, wins_eq_nat, abs_le] at h
  have h2 : (winsNat (rank r) S a : ℝ) ≤ (winsNat (rank r) S b : ℝ) + 1 := by linarith
  exact_mod_cast h2

lemma winsNat_le_of_mul_gt {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    {S : Finset (Fin 32)} (hS : 29 ≤ S.card) {M : ℕ} (hM : 1024 < S.card * M)
    {w : Fin 32} (hw : w ∈ S) :
    winsNat (rank r) S w ≤ M := by
  by_contra hgt
  push Not at hgt
  have hge : ∀ a ∈ S, M ≤ winsNat (rank r) S a := by
    intro a ha
    have := winsNat_le_add_one hbal hS hw ha
    omega
  have hsum : ∑ a ∈ S, winsNat (rank r) S a = 1024 := by
    simpa using sum_winsNat_eq_card (rank r) (rank_injective r) ⟨w, hw⟩
  have hle : ∑ _a ∈ S, M ≤ ∑ a ∈ S, winsNat (rank r) S a := Finset.sum_le_sum hge
  rw [Finset.sum_const, smul_eq_mul, hsum] at hle
  omega

lemma ge_of_mul_lt {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    {S : Finset (Fin 32)} (hS : 29 ≤ S.card) {L : ℕ} (hL : S.card * L < 1024)
    {w : Fin 32} (hw : w ∈ S) :
    L ≤ winsNat (rank r) S w := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ a ∈ S, winsNat (rank r) S a ≤ L := by
    intro a ha
    have := winsNat_le_add_one hbal hS ha hw
    omega
  have hsum : ∑ a ∈ S, winsNat (rank r) S a = 1024 := by
    simpa using sum_winsNat_eq_card (rank r) (rank_injective r) ⟨w, hw⟩
  have hsum_le : ∑ a ∈ S, winsNat (rank r) S a ≤ ∑ _a ∈ S, L := Finset.sum_le_sum hle
  rw [Finset.sum_const, smul_eq_mul, hsum] at hsum_le
  omega

lemma winSet_univ (r : Fin 1024 → Fin 32 ≃ Fin 32) (w : Fin 32) :
    winSet r Finset.univ w = pos0 r w := by
  ext i
  simp only [winSet, pos0, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    set z : Fin 32 := (r i).symm ⟨0, by omega⟩
    have hz0 : rank r i z = 0 := by simp [rank, z]
    by_cases hzw : z = w
    · rw [← hzw, hz0]
    · have hlt := h z (Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩)
      omega
  · intro h0 b hb
    have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
    have hne : rank r i b ≠ rank r i w := fun heq => hbw (rank_injective r i heq)
    omega

lemma winSet_erase_one (r : Fin 1024 → Fin 32 ≃ Fin 32) (x w : Fin 32) :
    winSet r (Finset.univ.erase x) w = pos0 r w ∪ pos01 r x w := by
  ext i
  simp only [winSet, pos0, pos01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hw0 : rank r i w = 0
    · exact Or.inl hw0
    · right
      set z0 : Fin 32 := (r i).symm ⟨0, by omega⟩
      have hz0 : rank r i z0 = 0 := by simp [rank, z0]
      have hz0_ne_w : z0 ≠ w := fun heq => hw0 (by rw [← heq, hz0])
      have hz0_eq_x : z0 = x := by
        by_contra hz0_ne_x
        have hmem : z0 ∈ (Finset.univ.erase x).erase w :=
          Finset.mem_erase.mpr ⟨hz0_ne_w, Finset.mem_erase.mpr ⟨hz0_ne_x, Finset.mem_univ z0⟩⟩
        have hlt := h z0 hmem
        omega
      have hx0 : rank r i x = 0 := by rw [← hz0_eq_x, hz0]
      set z1 : Fin 32 := (r i).symm ⟨1, by omega⟩
      have hz1 : rank r i z1 = 1 := by simp [rank, z1]
      have hz1_ne_x : z1 ≠ x := fun heq => by
        have : rank r i z1 = rank r i x := congrArg (rank r i) heq
        omega
      have hz1_eq_w : z1 = w := by
        by_contra hz1_ne_w
        have hmem : z1 ∈ (Finset.univ.erase x).erase w :=
          Finset.mem_erase.mpr ⟨hz1_ne_w, Finset.mem_erase.mpr ⟨hz1_ne_x, Finset.mem_univ z1⟩⟩
        have hlt := h z1 hmem
        omega
      exact ⟨hx0, by rw [← hz1_eq_w, hz1]⟩
  · rintro (hw0 | ⟨hx0, hw1⟩) b hb
    · have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
      have hne : rank r i b ≠ rank r i w := fun heq => hbw (rank_injective r i heq)
      omega
    · have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
      have hbx : b ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      have hne1 : rank r i b ≠ rank r i w := fun heq => hbw (rank_injective r i heq)
      have hne0 : rank r i b ≠ rank r i x := fun heq => hbx (rank_injective r i heq)
      omega

lemma disjoint_pos0_pos01 (r : Fin 1024 → Fin 32 ≃ Fin 32) (x w : Fin 32) :
    Disjoint (pos0 r w) (pos01 r x w) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [pos0, pos01, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

lemma disjoint_pos01_pos01 (r : Fin 1024 → Fin 32 ≃ Fin 32) {x y : Fin 32} (hxy : x ≠ y)
    (w : Fin 32) :
    Disjoint (pos01 r x w) (pos01 r y w) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [pos01, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hxy (rank_injective r i (by omega))

lemma disjoint_pos0_pos012 (r : Fin 1024 → Fin 32 ≃ Fin 32) (x y w : Fin 32) :
    Disjoint (pos0 r w) (pos012 r x y w) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [pos0, pos012, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

lemma disjoint_pos01_pos012 (r : Fin 1024 → Fin 32 ≃ Fin 32) (z x y w : Fin 32) :
    Disjoint (pos01 r z w) (pos012 r x y w) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [pos01, pos012, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

lemma card_pos0_eq_32 {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    (w : Fin 32) :
    (pos0 r w).card = 32 := by
  have huniv : (29 : ℕ) ≤ (Finset.univ : Finset (Fin 32)).card := by simp
  have havg := wins_eq_avg_of_gap_one_dvd (rank r) (rank_injective r)
    (S := Finset.univ) (q := 32) Finset.univ_nonempty (by simp) (hbal Finset.univ huniv)
    w (Finset.mem_univ w)
  rw [wins_eq_nat, winsNat_eq_card_winSet, winSet_univ] at havg
  exact_mod_cast havg

lemma winsNat_erase_one {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    (x w : Fin 32) :
    winsNat (rank r) (Finset.univ.erase x) w = 32 + (pos01 r x w).card := by
  rw [winsNat_eq_card_winSet, winSet_erase_one r x w,
    Finset.card_union_of_disjoint (disjoint_pos0_pos01 r x w), card_pos0_eq_32 hbal w]

lemma exists_unique_two_pos01 {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    (x : Fin 32) :
    ∃ s ∈ Finset.univ.erase x,
      (pos01 r x s).card = 2 ∧
      ∀ w ∈ Finset.univ.erase x, w ≠ s → (pos01 r x w).card = 1 := by
  set S : Finset (Fin 32) := Finset.univ.erase x
  have hcard : S.card = 31 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
    simp
  have hS29 : 29 ≤ S.card := by omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hge33 : ∀ w ∈ S, 33 ≤ winsNat (rank r) S w := fun w hw =>
    ge_of_mul_lt hbal hS29 (by omega) hw
  have hsum : ∑ w ∈ S, winsNat (rank r) S w = 1024 := by
    simpa using sum_winsNat_eq_card (rank r) (rank_injective r) hS_ne
  have hsum_excess : ∑ w ∈ S, (winsNat (rank r) S w - 33) = 1 := by
    have hsplit : ∑ w ∈ S, winsNat (rank r) S w =
        ∑ w ∈ S, ((winsNat (rank r) S w - 33) + 33) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have := hge33 w hw
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hsplit
    omega
  have hex : ∃ s ∈ S, winsNat (rank r) S s - 33 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ w ∈ S, (winsNat (rank r) S w - 33) = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨s, hsS, hs_ne⟩ := hex
  have hadd := Finset.add_sum_erase S (fun w => winsNat (rank r) S w - 33) hsS
  have hs_eq : winsNat (rank r) S s - 33 = 1 := by omega
  have hrest_sum : ∑ w ∈ S.erase s, (winsNat (rank r) S w - 33) = 0 := by omega
  have hrest_zero : ∀ w ∈ S.erase s, winsNat (rank r) S w - 33 = 0 :=
    Finset.sum_eq_zero_iff.mp hrest_sum
  refine ⟨s, hsS, ?_, ?_⟩
  · have hw := winsNat_erase_one hbal x s
    have h33 := hge33 s hsS
    change winsNat (rank r) S s = 32 + (pos01 r x s).card at hw
    omega
  · intro w hwS hws
    have hw := winsNat_erase_one hbal x w
    have h33 := hge33 w hwS
    have h0 := hrest_zero w (Finset.mem_erase.mpr ⟨hws, hwS⟩)
    change winsNat (rank r) S w = 32 + (pos01 r x w).card at hw
    omega

lemma pos0_subset_winSet (r : Fin 1024 → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (w : Fin 32) :
    pos0 r w ⊆ winSet r S w := by
  intro i hi
  simp only [pos0, winSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro b hb
  have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
  have hne : rank r i b ≠ rank r i w := fun heq => hbw (rank_injective r i heq)
  omega

lemma pos01_subset_winSet (r : Fin 1024 → Fin 32 ≃ Fin 32) {S : Finset (Fin 32)}
    {x w : Fin 32} (hx : x ∉ S) :
    pos01 r x w ⊆ winSet r S w := by
  intro i hi
  simp only [pos01, winSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro b hb
  have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
  have hbx : b ≠ x := fun heq => hx (heq ▸ Finset.mem_of_mem_erase hb)
  have hne1 : rank r i b ≠ rank r i w := fun heq => hbw (rank_injective r i heq)
  have hne0 : rank r i b ≠ rank r i x := fun heq => hbx (rank_injective r i heq)
  omega

lemma pos012_subset_winSet (r : Fin 1024 → Fin 32 ≃ Fin 32) {S : Finset (Fin 32)}
    {x y w : Fin 32} (hx : x ∉ S) (hy : y ∉ S) :
    pos012 r x y w ⊆ winSet r S w := by
  intro i hi
  simp only [pos012, winSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro b hb
  have hbw : b ≠ w := (Finset.mem_erase.mp hb).1
  have hbx : b ≠ x := fun heq => hx (heq ▸ Finset.mem_of_mem_erase hb)
  have hby : b ≠ y := fun heq => hy (heq ▸ Finset.mem_of_mem_erase hb)
  have hne2 : rank r i b ≠ rank r i w := fun heq => hbw (rank_injective r i heq)
  have hneX : rank r i b ≠ rank r i x := fun heq => hbx (rank_injective r i heq)
  have hneY : rank r i b ≠ rank r i y := fun heq => hby (rank_injective r i heq)
  rcases hi.1 with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩ <;> omega

lemma sum_four_le_35 {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1)
    {x y w : Fin 32} (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) :
    32 + (pos01 r x w).card + (pos01 r y w).card + (pos012 r x y w).card ≤ 35 := by
  set S : Finset (Fin 32) := (Finset.univ.erase x).erase y
  have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hcard : S.card = 30 := by
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x)]
    simp
  have hwS : w ∈ S :=
    Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
  have hxS : x ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hyS : y ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hle35 : (winSet r S w).card ≤ 35 := by
    rw [← winsNat_eq_card_winSet]
    exact winsNat_le_of_mul_gt hbal (by omega) (by omega) hwS
  have hsub : ((pos0 r w ∪ pos01 r x w) ∪ pos01 r y w) ∪ pos012 r x y w ⊆ winSet r S w := by
    refine Finset.union_subset ?_ (pos012_subset_winSet r hxS hyS)
    refine Finset.union_subset ?_ (pos01_subset_winSet r hyS)
    exact Finset.union_subset (pos0_subset_winSet r S w) (pos01_subset_winSet r hxS)
  have hd1 : Disjoint (pos0 r w) (pos01 r x w) := disjoint_pos0_pos01 r x w
  have hd2 : Disjoint (pos0 r w ∪ pos01 r x w) (pos01 r y w) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_pos0_pos01 r y w, disjoint_pos01_pos01 r hxy w⟩
  have hd3 : Disjoint ((pos0 r w ∪ pos01 r x w) ∪ pos01 r y w) (pos012 r x y w) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_pos0_pos012 r x y w, disjoint_pos01_pos012 r x x y w⟩,
       disjoint_pos01_pos012 r y x y w⟩
  have hcard_union := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, card_pos0_eq_32 hbal w] at hcard_union
  omega

lemma contradiction_of_balanced {r : Fin 1024 → Fin 32 ≃ Fin 32}
    (hbal : ∀ S : Finset (Fin 32), 29 ≤ S.card → ∀ a ∈ S, ∀ b ∈ S,
      |wins (rank r) S a - wins (rank r) S b| ≤ 1) : False := by
  let s : Fin 32 → Fin 32 := fun x => (exists_unique_two_pos01 hbal x).choose
  have hs_spec : ∀ x, s x ∈ Finset.univ.erase x ∧ (pos01 r x (s x)).card = 2 ∧
      ∀ w ∈ Finset.univ.erase x, w ≠ s x → (pos01 r x w).card = 1 :=
    fun x => (exists_unique_two_pos01 hbal x).choose_spec
  have hs_ne : ∀ x, s x ≠ x := fun x => (Finset.mem_erase.mp (hs_spec x).1).1
  have hs_two : ∀ x, (pos01 r x (s x)).card = 2 := fun x => (hs_spec x).2.1
  have hs_ge_one : ∀ x w, w ≠ x → 1 ≤ (pos01 r x w).card := by
    intro x w hwx
    by_cases hws : w = s x
    · rw [hws, hs_two x]
      omega
    · have h1 := (hs_spec x).2.2 w (Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩) hws
      omega
  have hs_inj : Function.Injective s := by
    intro x y hxy_eq
    by_contra hxy
    set w := s x
    have hwx : w ≠ x := hs_ne x
    have hwy : w ≠ y := by rw [hxy_eq]; exact hs_ne y
    have h1 : (pos01 r x w).card = 2 := hs_two x
    have h2 : (pos01 r y w).card = 2 := by rw [hxy_eq]; exact hs_two y
    have hbound := sum_four_le_35 hbal hxy hwx hwy
    omega
  have hs_surj : Function.Surjective s := Finite.injective_iff_surjective.mp hs_inj
  have hforbid : ∀ x y w, x ≠ y → w ≠ x → w ≠ y → (w = s x ∨ w = s y) →
      (pos012 r x y w).card = 0 := by
    intro x y w hxy hwx hwy hor
    have hbound := sum_four_le_35 hbal hxy hwx hwy
    rcases hor with rfl | rfl
    · have h1 := hs_two x
      have h2 := hs_ge_one y (s x) hwy
      omega
    · have h1 := hs_ge_one x (s y) hwx
      have h2 := hs_two y
      omega
  set a : Fin 32 := (r 0).symm ⟨0, by omega⟩
  set b : Fin 32 := (r 0).symm ⟨1, by omega⟩
  set w : Fin 32 := (r 0).symm ⟨2, by omega⟩
  have ha0 : rank r 0 a = 0 := by simp [rank, a]
  have hb1 : rank r 0 b = 1 := by simp [rank, b]
  have hw2 : rank r 0 w = 2 := by simp [rank, w]
  have hab : a ≠ b := fun h => by have := congrArg (rank r 0) h; omega
  have hwa : w ≠ a := fun h => by have := congrArg (rank r 0) h; omega
  have hwb : w ≠ b := fun h => by have := congrArg (rank r 0) h; omega
  have h0_mem : (0 : Fin 1024) ∈ pos012 r a b w := by
    simp only [pos012, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Or.inl ⟨ha0, hb1⟩, hw2⟩
  have hpos012_pos : 0 < (pos012 r a b w).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  obtain ⟨x, hx⟩ := hs_surj w
  have hwx : w ≠ x := hx ▸ hs_ne x
  by_cases hxa : x = a
  · have hzero := hforbid a b w hab hwa hwb (Or.inl (by rw [← hxa, hx]))
    omega
  · by_cases hxb : x = b
    · have hzero := hforbid a b w hab hwa hwb (Or.inr (by rw [← hxb, hx]))
      omega
    · set S : Finset (Fin 32) := ((Finset.univ.erase x).erase a).erase b
      have ha_mem : a ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxa, Finset.mem_univ a⟩
      have hb_mem : b ∈ (Finset.univ.erase x).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨Ne.symm hxb, Finset.mem_univ b⟩⟩
      have hcard : S.card = 29 := by
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
          Finset.card_erase_of_mem (Finset.mem_univ x)]
        simp
      have hwS : w ∈ S :=
        Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr
          ⟨hwa, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩⟩
      have hxS : x ∉ S := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
      have haS : a ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hbS : b ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
      have hle36 : (winSet r S w).card ≤ 36 := by
        rw [← winsNat_eq_card_winSet]
        exact winsNat_le_of_mul_gt hbal (by omega) (by omega) hwS
      have h0_sub : ({0} : Finset (Fin 1024)) ⊆ winSet r S w := by
        intro i hi
        rw [Finset.mem_singleton] at hi
        subst hi
        exact pos012_subset_winSet r haS hbS h0_mem
      have hsub : (((pos0 r w ∪ pos01 r x w) ∪ pos01 r a w) ∪ pos01 r b w) ∪ {0} ⊆
          winSet r S w := by
        refine Finset.union_subset ?_ h0_sub
        refine Finset.union_subset ?_ (pos01_subset_winSet r hbS)
        refine Finset.union_subset ?_ (pos01_subset_winSet r haS)
        exact Finset.union_subset (pos0_subset_winSet r S w) (pos01_subset_winSet r hxS)
      have hd1 : Disjoint (pos0 r w) (pos01 r x w) := disjoint_pos0_pos01 r x w
      have hd2 : Disjoint (pos0 r w ∪ pos01 r x w) (pos01 r a w) :=
        Finset.disjoint_union_left.mpr
          ⟨disjoint_pos0_pos01 r a w, disjoint_pos01_pos01 r hxa w⟩
      have hd3 : Disjoint ((pos0 r w ∪ pos01 r x w) ∪ pos01 r a w) (pos01 r b w) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨disjoint_pos0_pos01 r b w, disjoint_pos01_pos01 r hxb w⟩,
           disjoint_pos01_pos01 r hab w⟩
      have hd4 : Disjoint (((pos0 r w ∪ pos01 r x w) ∪ pos01 r a w) ∪ pos01 r b w) {0} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_union, pos0, pos01, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hcard_union := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        card_pos0_eq_32 hbal w, Finset.card_singleton] at hcard_union
      have hcx : (pos01 r x w).card = 2 := by rw [← hx]; exact hs_two x
      have hca : 1 ≤ (pos01 r a w).card := hs_ge_one a w hwa
      have hcb : 1 ≤ (pos01 r b w).card := hs_ge_one b w hwb
      omega

end Hole2

lemma hole_violation_29_1 (r : Fin 1024 → Fin 32 ≃ Fin 32) : violation r 29 1 := by
  by_contra hviol
  apply Hole2.contradiction_of_balanced (r := r)
  intro S hS a ha b hb
  by_contra hlt
  push Not at hlt
  exact hviol ⟨S, hS, a, ha, b, hb, hlt⟩

namespace Hole3

/-- Pairwise signed indicator for coordinate `j` and sign `s` beating `none`. -/
def ind {b m : ℕ} (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (i : Fin m) (j : Fin b) (s : Bool) : ℝ :=
  if rank i none < rank i (some (j, s)) then 1 else 0

/-- Signed product feature `w T i = ∏ j ∈ T, (ind i j true - ind i j false)`. -/
def w {b m : ℕ} (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (T : Finset (Fin b)) (i : Fin m) : ℝ :=
  ∏ j ∈ T, (ind rank i j true - ind rank i j false)

/-- Gram matrix entry `G T1 T2 = ∑ i, w T1 i * w T2 i`. -/
def gram {b m : ℕ} (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (T1 T2 : Finset (Fin b)) : ℝ :=
  ∑ i : Fin m, w rank T1 i * w rank T2 i

/-- Signed pairs associated with subset `P ⊆ T` (true on `P`, false on `T \ P`). -/
def edgeSet {b : ℕ} (T P : Finset (Fin b)) : Finset (Fin b × Bool) :=
  P.image (fun j => (j, true)) ∪ (T \ P).image (fun j => (j, false))

/-- Live bucket set for a pair of subsets `(P1, P2)` of `(T1, T2)`. -/
def liveSet {b : ℕ} (T1 P1 T2 P2 : Finset (Fin b)) : Finset (Option (Fin b × Bool)) :=
  insert none ((edgeSet T1 P1 ∪ edgeSet T2 P2).image some)

/-- Cardinality of `edgeSet T1 P1 ∪ edgeSet T2 P2`. -/
def pairCard {b : ℕ} (T1 P1 T2 P2 : Finset (Fin b)) : ℕ :=
  (P1 ∪ P2).card + ((T1 \ P1) ∪ (T2 \ P2)).card

/-- Ideal matrix entry obtained by replacing each `wins` with its average `m / S.card`. -/
noncomputable def idealMat {b : ℕ} (m : ℕ) (T1 T2 : Finset (Fin b)) : ℝ :=
  ∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
    (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
      ((m : ℝ) / ((liveSet T1 P1 T2 P2).card : ℝ))

/-- Diagonal generating polynomial whose integral over `[0, 1]` evaluates `idealMat m T T / m`. -/
def diagPoly {b : ℕ} (T : Finset (Fin b)) (x : ℝ) : ℝ :=
  ∑ P1 ∈ T.powerset, ∑ P2 ∈ T.powerset,
    (-1 : ℝ) ^ (T \ P1).card * (-1 : ℝ) ^ (T \ P2).card * x ^ pairCard T P1 T P2

lemma prod_ite_one_zero {α : Type*} (P : Finset α) (p : α → Prop) [DecidablePred p]
    [Decidable (∀ j ∈ P, p j)] :
    (∏ j ∈ P, if p j then (1 : ℝ) else 0) = if ∀ j ∈ P, p j then 1 else 0 := by
  by_cases h : ∀ j ∈ P, p j
  · rw [if_pos h]
    exact Finset.prod_eq_one fun j hj => if_pos (h j hj)
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨j, hj, hnj⟩
    exact Finset.prod_eq_zero hj (if_neg hnj)

lemma sum_powerset_insert {α : Type*} [DecidableEq α] {T : Finset α} {a : α} (ha : a ∉ T)
    (f : Finset α → ℝ) :
    ∑ P ∈ (insert a T).powerset, f P =
      ∑ P ∈ T.powerset, (f P + f (insert a P)) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
  · intro P1 hP1 P2 hP2 h
    have h1 : a ∉ P1 := fun hmem => ha (Finset.mem_powerset.mp hP1 hmem)
    have h2 : a ∉ P2 := fun hmem => ha (Finset.mem_powerset.mp hP2 hmem)
    have he := congrArg (fun s => s.erase a) h
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he
  · rw [Finset.disjoint_left]
    intro P hP1 hP2
    rcases Finset.mem_image.mp hP2 with ⟨Q, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hP1 (Finset.mem_insert_self a Q))

lemma edgeSet_union_eq {b : ℕ} (T1 P1 T2 P2 : Finset (Fin b)) :
    edgeSet T1 P1 ∪ edgeSet T2 P2 =
      (P1 ∪ P2).image (fun j => (j, true)) ∪
        ((T1 \ P1) ∪ (T2 \ P2)).image (fun j => (j, false)) := by
  ext ⟨j, s⟩
  cases s <;> simp [edgeSet]

lemma card_edgeSet_union {b : ℕ} (T1 P1 T2 P2 : Finset (Fin b)) :
    (edgeSet T1 P1 ∪ edgeSet T2 P2).card = pairCard T1 P1 T2 P2 := by
  rw [edgeSet_union_eq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rfl
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    simp at h

lemma card_liveSet {b : ℕ} (T1 P1 T2 P2 : Finset (Fin b)) :
    (liveSet T1 P1 T2 P2).card = pairCard T1 P1 T2 P2 + 1 := by
  unfold liveSet
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Option.some_injective _),
      card_edgeSet_union]
  simp

lemma pairCard_symm {b : ℕ} (T1 P1 T2 P2 : Finset (Fin b)) :
    pairCard T1 P1 T2 P2 = pairCard T2 P2 T1 P1 := by
  unfold pairCard
  rw [Finset.union_comm P1 P2, Finset.union_comm (T1 \ P1) (T2 \ P2)]

lemma w_expand {b m : ℕ} (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (T : Finset (Fin b)) (i : Fin m) :
    w rank T i =
      ∑ P ∈ T.powerset, (-1 : ℝ) ^ (T \ P).card *
        (if ∀ y ∈ edgeSet T P, rank i none < rank i (some y) then 1 else 0) := by
  unfold w
  have hsub :
      (∏ j ∈ T, (ind rank i j true - ind rank i j false)) =
        ∏ j ∈ T, (ind rank i j true + (-ind rank i j false)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hneg :
      (∏ j ∈ T \ P, -ind rank i j false) =
        (-1 : ℝ) ^ (T \ P).card * ∏ j ∈ T \ P, ind rank i j false := by
    have h1 : (∏ j ∈ T \ P, -ind rank i j false) =
        ∏ j ∈ T \ P, ((-1 : ℝ) * ind rank i j false) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hneg]
  have htrue :
      (∏ j ∈ P, ind rank i j true) =
        if ∀ j ∈ P, rank i none < rank i (some (j, true)) then (1 : ℝ) else 0 := by
    unfold ind
    exact prod_ite_one_zero P (fun j => rank i none < rank i (some (j, true)))
  have hfalse :
      (∏ j ∈ T \ P, ind rank i j false) =
        if ∀ j ∈ T \ P, rank i none < rank i (some (j, false)) then (1 : ℝ) else 0 := by
    unfold ind
    exact prod_ite_one_zero (T \ P) (fun j => rank i none < rank i (some (j, false)))
  rw [htrue, hfalse]
  have hiff :
      ((∀ j ∈ P, rank i none < rank i (some (j, true))) ∧
       (∀ j ∈ T \ P, rank i none < rank i (some (j, false)))) ↔
      (∀ y ∈ edgeSet T P, rank i none < rank i (some y)) := by
    constructor
    · rintro ⟨h1, h2⟩ y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases Finset.mem_image.mp hy1 with ⟨j, hj, rfl⟩
        exact h1 j hj
      · rcases Finset.mem_image.mp hy2 with ⟨j, hj, rfl⟩
        exact h2 j hj
    · intro h
      refine ⟨fun j hj => h (j, true) ?_, fun j hj => h (j, false) ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  by_cases h1 : ∀ j ∈ P, rank i none < rank i (some (j, true))
  · by_cases h2 : ∀ j ∈ T \ P, rank i none < rank i (some (j, false))
    · have h3 : ∀ y ∈ edgeSet T P, rank i none < rank i (some y) := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3]
      ring
    · have h3 : ¬ ∀ y ∈ edgeSet T P, rank i none < rank i (some y) := fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
      ring
  · have h3 : ¬ ∀ y ∈ edgeSet T P, rank i none < rank i (some y) := fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]
    ring

lemma gram_eq_sum_wins {b m : ℕ} (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (T1 T2 : Finset (Fin b)) :
    gram rank T1 T2 =
      ∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
        (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
          wins rank (liveSet T1 P1 T2 P2) none := by
  classical
  unfold gram
  have hterm : ∀ i : Fin m,
      w rank T1 i * w rank T2 i =
        ∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
          (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
            (if ∀ x ∈ (liveSet T1 P1 T2 P2).erase none, rank i none < rank i x
             then (1 : ℝ) else 0) := by
    intro i
    rw [w_expand rank T1 i, w_expand rank T2 i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P2 _ => ?_
    have hiff :
        ((∀ y ∈ edgeSet T1 P1, rank i none < rank i (some y)) ∧
         (∀ y ∈ edgeSet T2 P2, rank i none < rank i (some y))) ↔
        (∀ x ∈ (liveSet T1 P1 T2 P2).erase none, rank i none < rank i x) := by
      have her :
          (liveSet T1 P1 T2 P2).erase none = (edgeSet T1 P1 ∪ edgeSet T2 P2).image some := by
        unfold liveSet
        rw [Finset.erase_insert]
        simp
      rw [her]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact h1 y hy1
        · exact h2 y hy2
      · intro h
        refine ⟨fun y hy => h (some y) ?_, fun y hy => h (some y) ?_⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hy)
        · exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ hy)
    by_cases h1 : ∀ y ∈ edgeSet T1 P1, rank i none < rank i (some y)
    · by_cases h2 : ∀ y ∈ edgeSet T2 P2, rank i none < rank i (some y)
      · have h3 := hiff.mp ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos h3]
        ring
      · have h3 : ¬ ∀ x ∈ (liveSet T1 P1 T2 P2).erase none, rank i none < rank i x :=
          fun h => h2 (hiff.mpr h).2
        rw [if_pos h1, if_neg h2, if_neg h3]
        ring
    · have h3 : ¬ ∀ x ∈ (liveSet T1 P1 T2 P2).erase none, rank i none < rank i x :=
        fun h => h1 (hiff.mpr h).1
      rw [if_neg h1, if_neg h3]
      ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P2 _ => ?_
  unfold wins
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

lemma abs_gram_sub_idealMat_le {b t m : ℕ}
    (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (hinj : ∀ i, Function.Injective (rank i))
    {g : ℝ} (hbal : balanced rank g)
    {T1 T2 : Finset (Fin b)} (hT1 : T1.card = t) (hT2 : T2.card = t) :
    |gram rank T1 T2 - idealMat m T1 T2| ≤ (4 : ℝ) ^ t * g := by
  rw [gram_eq_sum_wins, idealMat]
  have hsub :
      (∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
          (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
            wins rank (liveSet T1 P1 T2 P2) none) -
        (∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
          (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
            ((m : ℝ) / ((liveSet T1 P1 T2 P2).card : ℝ))) =
      ∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
        (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
          (wins rank (liveSet T1 P1 T2 P2) none -
            (m : ℝ) / ((liveSet T1 P1 T2 P2).card : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P1 _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P2 _ => ?_
    ring
  rw [hsub]
  calc
    |∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
        (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
          (wins rank (liveSet T1 P1 T2 P2) none -
            (m : ℝ) / ((liveSet T1 P1 T2 P2).card : ℝ))|
        ≤ ∑ P1 ∈ T1.powerset, |∑ P2 ∈ T2.powerset,
            (-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
              (wins rank (liveSet T1 P1 T2 P2) none -
                (m : ℝ) / ((liveSet T1 P1 T2 P2).card : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P1 ∈ T1.powerset, ∑ P2 ∈ T2.powerset,
          |(-1 : ℝ) ^ (T1 \ P1).card * (-1 : ℝ) ^ (T2 \ P2).card *
            (wins rank (liveSet T1 P1 T2 P2) none -
              (m : ℝ) / ((liveSet T1 P1 T2 P2).card : ℝ))| := by
          refine Finset.sum_le_sum fun P1 _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P1 ∈ T1.powerset, ∑ _P2 ∈ T2.powerset, g := by
          refine Finset.sum_le_sum fun P1 _ => Finset.sum_le_sum fun P2 _ => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_pow]
          simp only [abs_neg, abs_one, one_pow, one_mul]
          have hmem : none ∈ liveSet T1 P1 T2 P2 := Finset.mem_insert_self _ _
          have havg := wins_sub_avg_le rank hinj hmem (fun x hx y hy => hbal _ x y hx hy)
          simpa [Fintype.card_fin] using havg
    _ = (4 : ℝ) ^ t * g := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, hT1, hT2]
          push_cast
          have h4 : (2 : ℝ) ^ t * (2 : ℝ) ^ t = (4 : ℝ) ^ t := by
            rw [← mul_pow]
            norm_num
          linarith [show (2 : ℝ) ^ t * ((2 : ℝ) ^ t * g) = ((2 : ℝ) ^ t * (2 : ℝ) ^ t) * g by ring,
            congrArg (· * g) h4]

lemma idealMat_symm {b : ℕ} (m : ℕ) (T1 T2 : Finset (Fin b)) :
    idealMat m T1 T2 = idealMat m T2 T1 := by
  unfold idealMat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P2 _ => Finset.sum_congr rfl fun P1 _ => ?_
  rw [card_liveSet, card_liveSet, pairCard_symm T1 P1 T2 P2]
  ring

lemma idealMat_eq_zero_of_exists_mem_notMem {b : ℕ} (m : ℕ)
    {T1 T2 : Finset (Fin b)} {a : Fin b} (ha1 : a ∈ T1) (ha2 : a ∉ T2) :
    idealMat m T1 T2 = 0 := by
  let T1' := T1.erase a
  have ha1' : a ∉ T1' := Finset.notMem_erase a T1
  have hT1 : insert a T1' = T1 := Finset.insert_erase ha1
  unfold idealMat
  rw [← hT1, sum_powerset_insert ha1']
  refine Finset.sum_eq_zero fun Q hQ => ?_
  have hQsub : Q ⊆ T1' := Finset.mem_powerset.mp hQ
  have haQ : a ∉ Q := fun h => ha1' (hQsub h)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun P2 hP2 => ?_
  have hP2sub : P2 ⊆ T2 := Finset.mem_powerset.mp hP2
  have haP2 : a ∉ P2 := fun h => ha2 (hP2sub h)
  have hsdiff1 : insert a T1' \ Q = insert a (T1' \ Q) :=
    Finset.insert_sdiff_of_notMem T1' haQ
  have hsdiff2 : insert a T1' \ insert a Q = T1' \ Q := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hnx⟩
      · exact absurd (Or.inl rfl) hnx
      · exact ⟨hx, fun hxQ => hnx (Or.inr hxQ)⟩
    · rintro ⟨hx, hnx⟩
      refine ⟨Or.inr hx, ?_⟩
      rintro (rfl | hxQ)
      · exact ha1' hx
      · exact hnx hxQ
  have haSdiff : a ∉ T1' \ Q := fun h => ha1' (Finset.mem_sdiff.mp h).1
  have haT2Sdiff : a ∉ T2 \ P2 := fun h => ha2 (Finset.mem_sdiff.mp h).1
  have hcardSdiff : (insert a T1' \ Q).card = (T1' \ Q).card + 1 := by
    rw [hsdiff1, Finset.card_insert_of_notMem haSdiff]
  have hcardPair :
      pairCard (insert a T1') Q T2 P2 = pairCard (insert a T1') (insert a Q) T2 P2 := by
    unfold pairCard
    rw [hsdiff1, hsdiff2, Finset.insert_union, Finset.insert_union]
    have haU1 : a ∉ (T1' \ Q) ∪ (T2 \ P2) := by
      simp [haSdiff, haT2Sdiff]
    have haU2 : a ∉ Q ∪ P2 := by
      simp [haQ, haP2]
    rw [Finset.card_insert_of_notMem haU1, Finset.card_insert_of_notMem haU2]
    omega
  rw [card_liveSet, card_liveSet, hcardPair, hcardSdiff, hsdiff2, pow_succ]
  ring

lemma idealMat_eq_zero_of_ne {b : ℕ} (m : ℕ) {T1 T2 : Finset (Fin b)} (hne : T1 ≠ T2) :
    idealMat m T1 T2 = 0 := by
  have hex : ∃ a, (a ∈ T1 ∧ a ∉ T2) ∨ (a ∈ T2 ∧ a ∉ T1) := by
    by_contra h
    push Not at h
    apply hne
    ext a
    exact ⟨(h a).1, (h a).2⟩
  rcases hex with ⟨a, ⟨ha1, ha2⟩ | ⟨ha2, ha1⟩⟩
  · exact idealMat_eq_zero_of_exists_mem_notMem m ha1 ha2
  · rw [idealMat_symm]
    exact idealMat_eq_zero_of_exists_mem_notMem m ha2 ha1

lemma diagPoly_eq {b : ℕ} (T : Finset (Fin b)) (x : ℝ) :
    diagPoly T x = (2 * x * (1 - x)) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    simp [diagPoly, pairCard]
  | insert a T ha ih =>
    unfold diagPoly
    rw [sum_powerset_insert ha]
    have hinner : ∀ P1 ∈ T.powerset,
        (∑ P2 ∈ (insert a T).powerset,
            (-1 : ℝ) ^ (insert a T \ P1).card * (-1 : ℝ) ^ (insert a T \ P2).card *
              x ^ pairCard (insert a T) P1 (insert a T) P2) +
          (∑ P2 ∈ (insert a T).powerset,
            (-1 : ℝ) ^ (insert a T \ insert a P1).card * (-1 : ℝ) ^ (insert a T \ P2).card *
              x ^ pairCard (insert a T) (insert a P1) (insert a T) P2) =
        (2 * x * (1 - x)) *
          ∑ P2 ∈ T.powerset,
            (-1 : ℝ) ^ (T \ P1).card * (-1 : ℝ) ^ (T \ P2).card *
              x ^ pairCard T P1 T P2 := by
      intro P1 hP1
      rw [sum_powerset_insert ha, sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P2 hP2 => ?_
      have haP1 : a ∉ P1 := fun h => ha (Finset.mem_powerset.mp hP1 h)
      have haP2 : a ∉ P2 := fun h => ha (Finset.mem_powerset.mp hP2 h)
      have haS1 : a ∉ T \ P1 := fun h => ha (Finset.mem_sdiff.mp h).1
      have haS2 : a ∉ T \ P2 := fun h => ha (Finset.mem_sdiff.mp h).1
      have haU1 : a ∉ P1 ∪ P2 := by simp [haP1, haP2]
      have haU2 : a ∉ (T \ P1) ∪ (T \ P2) := by simp [haS1, haS2]
      have hs1 : insert a T \ P1 = insert a (T \ P1) := Finset.insert_sdiff_of_notMem T haP1
      have hs2 : insert a T \ P2 = insert a (T \ P2) := Finset.insert_sdiff_of_notMem T haP2
      have hsi1 : insert a T \ insert a P1 = T \ P1 := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hny⟩
          · exact absurd (Or.inl rfl) hny
          · exact ⟨hy, fun h => hny (Or.inr h)⟩
        · rintro ⟨hy, hny⟩
          refine ⟨Or.inr hy, ?_⟩
          rintro (rfl | h)
          · exact ha hy
          · exact hny h
      have hsi2 : insert a T \ insert a P2 = T \ P2 := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hny⟩
          · exact absurd (Or.inl rfl) hny
          · exact ⟨hy, fun h => hny (Or.inr h)⟩
        · rintro ⟨hy, hny⟩
          refine ⟨Or.inr hy, ?_⟩
          rintro (rfl | h)
          · exact ha hy
          · exact hny h
      have hc1 : (insert a T \ P1).card = (T \ P1).card + 1 := by
        rw [hs1, Finset.card_insert_of_notMem haS1]
      have hc2 : (insert a T \ P2).card = (T \ P2).card + 1 := by
        rw [hs2, Finset.card_insert_of_notMem haS2]
      have hp00 : pairCard (insert a T) P1 (insert a T) P2 = pairCard T P1 T P2 + 1 := by
        unfold pairCard
        rw [hs1, hs2, Finset.insert_union, Finset.union_insert, Finset.insert_idem,
            Finset.card_insert_of_notMem haU2]
        omega
      have hp01 : pairCard (insert a T) P1 (insert a T) (insert a P2) = pairCard T P1 T P2 + 2 := by
        unfold pairCard
        rw [hs1, hsi2, Finset.union_insert, Finset.insert_union,
            Finset.card_insert_of_notMem haU1, Finset.card_insert_of_notMem haU2]
        omega
      have hp10 : pairCard (insert a T) (insert a P1) (insert a T) P2 = pairCard T P1 T P2 + 2 := by
        unfold pairCard
        rw [hsi1, hs2, Finset.insert_union, Finset.union_insert,
            Finset.card_insert_of_notMem haU1, Finset.card_insert_of_notMem haU2]
        omega
      have hp11 :
          pairCard (insert a T) (insert a P1) (insert a T) (insert a P2) =
            pairCard T P1 T P2 + 1 := by
        unfold pairCard
        rw [hsi1, hsi2, Finset.insert_union, Finset.union_insert, Finset.insert_idem,
            Finset.card_insert_of_notMem haU1]
        omega
      rw [hc1, hc2, hsi1, hsi2, hp00, hp01, hp10, hp11]
      simp only [pow_succ]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    change (2 * x * (1 - x)) * diagPoly T x = (2 * x * (1 - x)) ^ (insert a T).card
    rw [ih, Finset.card_insert_of_notMem ha, pow_succ']

lemma integral_pow_zero_one (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k = 1 / ((k : ℝ) + 1) := by
  rw [integral_pow]
  simp [zero_pow (Nat.succ_ne_zero k)]

lemma idealMat_diag {b : ℕ} (m : ℕ) (T : Finset (Fin b)) :
    idealMat m T T = (m : ℝ) * c T.card := by
  have hint :
      idealMat m T T = (m : ℝ) * ∫ x in (0 : ℝ)..1, diagPoly T x := by
    unfold idealMat diagPoly
    have h1 :
        (∑ P1 ∈ T.powerset, ∑ P2 ∈ T.powerset,
            (-1 : ℝ) ^ (T \ P1).card * (-1 : ℝ) ^ (T \ P2).card *
              ((m : ℝ) / ((liveSet T P1 T P2).card : ℝ))) =
          (m : ℝ) * ∑ P1 ∈ T.powerset,
            ∫ x in (0 : ℝ)..1, ∑ P2 ∈ T.powerset,
              (-1 : ℝ) ^ (T \ P1).card * (-1 : ℝ) ^ (T \ P2).card *
                x ^ pairCard T P1 T P2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P1 _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun P2 _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_pow_zero_one, card_liveSet]
        push_cast
        ring
      · intro P2 _
        exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [h1]
    congr 1
    rw [← intervalIntegral.integral_finsetSum]
    intro P1 _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hint]
  have hpoly :
      (∫ x in (0 : ℝ)..1, diagPoly T x) =
        2 ^ T.card * ∫ x in (0 : ℝ)..1, x ^ T.card * (1 - x) ^ T.card := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [diagPoly_eq]
    rw [mul_pow, mul_pow]
    ring
  rw [hpoly, integral_pow_mul_one_sub_pow T.card T.card]
  unfold c
  rw [show T.card + T.card + 1 = 2 * T.card + 1 by omega]
  ring

lemma trace_sq_le_mul_frob {b m : ℕ} (rank : Fin m → Option (Fin b × Bool) → ℕ)
    (I : Finset (Finset (Fin b))) :
    (∑ T ∈ I, gram rank T T) ^ 2 ≤
      (m : ℝ) * ∑ T1 ∈ I, ∑ T2 ∈ I, (gram rank T1 T2) ^ 2 := by
  let A : Fin m → Fin m → ℝ := fun i i' => ∑ T ∈ I, w rank T i * w rank T i'
  have htr : ∑ T ∈ I, gram rank T T = ∑ i : Fin m, A i i := by
    unfold gram
    rw [Finset.sum_comm]
  have hfrob :
      ∑ T1 ∈ I, ∑ T2 ∈ I, (gram rank T1 T2) ^ 2 =
        ∑ i : Fin m, ∑ i' : Fin m, (A i i') ^ 2 := by
    have h1 :
        ∑ T1 ∈ I, ∑ T2 ∈ I, (gram rank T1 T2) ^ 2 =
          ∑ T1 ∈ I, ∑ T2 ∈ I, ∑ i : Fin m, ∑ i' : Fin m,
            (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i') := by
      refine Finset.sum_congr rfl fun T1 _ => Finset.sum_congr rfl fun T2 _ => ?_
      unfold gram
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have h2 :
        ∑ i : Fin m, ∑ i' : Fin m, (A i i') ^ 2 =
          ∑ i : Fin m, ∑ i' : Fin m, ∑ T1 ∈ I, ∑ T2 ∈ I,
            (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i') := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      dsimp [A]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T1 _ => ?_
      rw [Finset.mul_sum]
    rw [h1, h2]
    calc
      ∑ T1 ∈ I, ∑ T2 ∈ I, ∑ i : Fin m, ∑ i' : Fin m,
          (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i')
          = ∑ T1 ∈ I, ∑ i : Fin m, ∑ T2 ∈ I, ∑ i' : Fin m,
              (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i') := by
            refine Finset.sum_congr rfl fun T1 _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ T1 ∈ I, ∑ T2 ∈ I, ∑ i' : Fin m,
              (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i') :=
            Finset.sum_comm
      _ = ∑ i : Fin m, ∑ T1 ∈ I, ∑ i' : Fin m, ∑ T2 ∈ I,
              (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i') := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T1 _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ i' : Fin m, ∑ T1 ∈ I, ∑ T2 ∈ I,
              (w rank T1 i * w rank T1 i') * (w rank T2 i * w rank T2 i') := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hdiag : ∑ i : Fin m, (A i i) ^ 2 ≤ ∑ i : Fin m, ∑ i' : Fin m, (A i i') ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun i' _ => sq_nonneg (A i i')) (Finset.mem_univ i)
  have hcs :
      (∑ i : Fin m, A i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (A i i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun i => A i i)
    simpa [Fintype.card_fin] using h
  rw [htr, hfrob]
  calc
    (∑ i : Fin m, A i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (A i i) ^ 2 := hcs
    _ ≤ (m : ℝ) * ∑ i : Fin m, ∑ i' : Fin m, (A i i') ^ 2 := by
      exact mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg m)

lemma c_pos (t : ℕ) : 0 < c t := by
  unfold c
  have h1 : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h2 : (0 : ℝ) < (t.factorial : ℝ) ^ 2 := by
    have ht : 0 < t.factorial := Nat.factorial_pos t
    positivity
  have h3 : (0 : ℝ) < ((2 * t + 1).factorial : ℝ) := by
    have ht : 0 < (2 * t + 1).factorial := Nat.factorial_pos _
    positivity
  exact div_pos (mul_pos h1 h2) h3

lemma frob_upper_bound {α : Type*} [DecidableEq α] (I : Finset α) (hI : I.Nonempty)
    (G : α → α → ℝ) (d ε : ℝ)
    (hdiag : ∀ T ∈ I, |G T T - d| ≤ ε)
    (hoff : ∀ T1 ∈ I, ∀ T2 ∈ I, T1 ≠ T2 → |G T1 T2| ≤ ε) :
    ∑ T1 ∈ I, ∑ T2 ∈ I, (G T1 T2) ^ 2 ≤
      (∑ T ∈ I, G T T) ^ 2 / (I.card : ℝ) + (I.card : ℝ) ^ 2 * ε ^ 2 := by
  set N : ℝ := (I.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr hI.card_pos
  set tr : ℝ := ∑ T ∈ I, G T T
  have hsplit :
      ∑ T1 ∈ I, ∑ T2 ∈ I, (G T1 T2) ^ 2 =
        (∑ T ∈ I, (G T T) ^ 2) + ∑ T1 ∈ I, ∑ T2 ∈ I.erase T1, (G T1 T2) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T1 hT1 => ?_
    rw [Finset.add_sum_erase I (fun T2 => (G T1 T2) ^ 2) hT1]
  have hoff_le :
      ∑ T1 ∈ I, ∑ T2 ∈ I.erase T1, (G T1 T2) ^ 2 ≤ N * (N - 1) * ε ^ 2 := by
    calc
      ∑ T1 ∈ I, ∑ T2 ∈ I.erase T1, (G T1 T2) ^ 2
          ≤ ∑ T1 ∈ I, ∑ _T2 ∈ I.erase T1, ε ^ 2 := by
            refine Finset.sum_le_sum fun T1 hT1 => Finset.sum_le_sum fun T2 hT2 => ?_
            have hne : T1 ≠ T2 := (Finset.ne_of_mem_erase hT2).symm
            have hT2I : T2 ∈ I := Finset.mem_of_mem_erase hT2
            have habs : |G T1 T2| ≤ ε := hoff T1 hT1 T2 hT2I hne
            have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) habs
            nlinarith [sq_abs (G T1 T2), abs_nonneg (G T1 T2)]
      _ = ∑ T1 ∈ I, ((I.erase T1).card : ℝ) * ε ^ 2 := by
            refine Finset.sum_congr rfl fun T1 _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _T1 ∈ I, (N - 1) * ε ^ 2 := by
            refine Finset.sum_congr rfl fun T1 hT1 => ?_
            have hcard : (I.erase T1).card = I.card - 1 := Finset.card_erase_of_mem hT1
            have h1le : 1 ≤ I.card := hI.card_pos
            rw [hcard, Nat.cast_sub h1le, Nat.cast_one]
      _ = N * (N - 1) * ε ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  have hdiag_le : ∑ T ∈ I, (G T T) ^ 2 ≤ tr ^ 2 / N + N * ε ^ 2 := by
    have hvar :
        ∑ T ∈ I, (G T T - d) ^ 2 =
          (∑ T ∈ I, (G T T) ^ 2) - 2 * d * tr + N * d ^ 2 := by
      have hexp : ∀ T ∈ I, (G T T - d) ^ 2 = (G T T) ^ 2 - 2 * d * G T T + d ^ 2 := by
        intro T _
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hdiff :
        (∑ T ∈ I, (G T T - d) ^ 2) - ((∑ T ∈ I, (G T T) ^ 2) - tr ^ 2 / N) =
          (tr - N * d) ^ 2 / N := by
      rw [hvar]
      field_simp [hNpos.ne']
      ring
    have hsq_nonneg : 0 ≤ (tr - N * d) ^ 2 / N := by positivity
    have hbound : ∑ T ∈ I, (G T T - d) ^ 2 ≤ N * ε ^ 2 := by
      calc
        ∑ T ∈ I, (G T T - d) ^ 2 ≤ ∑ _T ∈ I, ε ^ 2 := by
          refine Finset.sum_le_sum fun T hT => ?_
          have habs := hdiag T hT
          have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) habs
          nlinarith [sq_abs (G T T - d), abs_nonneg (G T T - d)]
        _ = N * ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  rw [hsplit]
  nlinarith

end Hole3

lemma hole_general_lower_bound (b t m : ℕ) (hm : 0 < m) (hchoose : 2 * m ≤ b.choose t)
    (r : Fin m → Option (Fin b × Bool) ≃ Fin (2 * b + 1)) (g : ℝ)
    (hbal : balanced (fun i a => (r i a).val) g) :
    c t * Real.sqrt m / (4 * 4 ^ t) ≤ g := by
  let rank : Fin m → Option (Fin b × Bool) → ℕ := fun i a => (r i a).val
  have hinj : ∀ i : Fin m, Function.Injective (rank i) := fun i =>
    Fin.val_injective.comp (r i).injective
  have hg0 : 0 ≤ g := by
    have h := hbal {none} none none (Finset.mem_singleton_self none) (Finset.mem_singleton_self none)
    simpa using h
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm1
  have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hmpos)
    nlinarith
  have hcpos : 0 < c t := Hole3.c_pos t
  set d : ℝ := (m : ℝ) * c t
  set ε : ℝ := (4 : ℝ) ^ t * g
  have hdpos : 0 < d := mul_pos hmpos hcpos
  have hε0 : 0 ≤ ε := mul_nonneg (le_of_lt h4pos) hg0
  suffices hgoal : d / (4 * Real.sqrt (m : ℝ)) ≤ ε by
    have hrewrite : d / (4 * Real.sqrt (m : ℝ)) = c t * Real.sqrt (m : ℝ) / 4 := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hmpos)
      dsimp [d]
      field_simp [hsqrt_pos.ne']
      nlinarith
    rw [hrewrite] at hgoal
    have hdiv : c t * Real.sqrt (m : ℝ) / (4 * (4 : ℝ) ^ t) =
        (c t * Real.sqrt (m : ℝ) / 4) / (4 : ℝ) ^ t := by ring
    rw [hdiv, div_le_iff₀ h4pos]
    simpa [ε, mul_comm] using hgoal
  by_cases hde : d ≤ ε
  · calc
      d / (4 * Real.sqrt (m : ℝ)) ≤ d / 4 := by
        exact div_le_div_of_nonneg_left (le_of_lt hdpos) (by norm_num) (by linarith)
      _ ≤ d := by linarith
      _ ≤ ε := hde
  · push Not at hde
    have hdme_pos : 0 < d - ε := sub_pos.mpr hde
    let I : Finset (Finset (Fin b)) := (Finset.univ : Finset (Fin b)).powersetCard t
    have hIcard : I.card = b.choose t := by
      simp [I]
    have h2mN_nat : 2 * m ≤ I.card := by omega
    have hIpos_nat : 0 < I.card := by omega
    have hI_nonempty : I.Nonempty := Finset.card_pos.mp hIpos_nat
    set N : ℝ := (I.card : ℝ)
    have hNpos : 0 < N := Nat.cast_pos.mpr hIpos_nat
    have h2mN : 2 * (m : ℝ) ≤ N := by
      dsimp [N]
      exact_mod_cast h2mN_nat
    have hdiag_err : ∀ T ∈ I, |Hole3.gram rank T T - d| ≤ ε := by
      intro T hT
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
      have h := Hole3.abs_gram_sub_idealMat_le rank hinj hbal hTcard hTcard
      rw [Hole3.idealMat_diag, hTcard] at h
      exact h
    have hoff_err : ∀ T1 ∈ I, ∀ T2 ∈ I, T1 ≠ T2 → |Hole3.gram rank T1 T2| ≤ ε := by
      intro T1 hT1 T2 hT2 hne
      have hT1card : T1.card = t := (Finset.mem_powersetCard.mp hT1).2
      have hT2card : T2.card = t := (Finset.mem_powersetCard.mp hT2).2
      have h := Hole3.abs_gram_sub_idealMat_le rank hinj hbal hT1card hT2card
      rw [Hole3.idealMat_eq_zero_of_ne m hne, sub_zero] at h
      exact h
    set tr : ℝ := ∑ T ∈ I, Hole3.gram rank T T
    set frob : ℝ := ∑ T1 ∈ I, ∑ T2 ∈ I, (Hole3.gram rank T1 T2) ^ 2
    have htr_ge : N * (d - ε) ≤ tr := by
      calc
        N * (d - ε) = ∑ _T ∈ I, (d - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ I, Hole3.gram rank T T := by
          refine Finset.sum_le_sum fun T hT => ?_
          have h := (abs_le.mp (hdiag_err T hT)).1
          linarith
    have htr_pos : 0 < tr := lt_of_lt_of_le (mul_pos hNpos hdme_pos) htr_ge
    have hcs : tr ^ 2 ≤ (m : ℝ) * frob := Hole3.trace_sq_le_mul_frob rank I
    have hfrob_le : frob ≤ tr ^ 2 / N + N ^ 2 * ε ^ 2 :=
      Hole3.frob_upper_bound I hI_nonempty (Hole3.gram rank) d ε hdiag_err hoff_err
    have hcomb1 : tr ^ 2 / (m : ℝ) ≤ tr ^ 2 / N + N ^ 2 * ε ^ 2 := by
      have h1 : tr ^ 2 / (m : ℝ) ≤ frob := (div_le_iff₀ hmpos).mpr (by linarith)
      linarith
    have hinv : 1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) - 1 / N := by
      have h1 : 1 / N ≤ 1 / (2 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) h2mN
      have h2 : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
        field_simp [hmpos.ne']
        ring
      linarith
    have htr_sq_ge : (N * (d - ε)) ^ 2 ≤ tr ^ 2 := by
      nlinarith [mul_pos hNpos hdme_pos]
    have hcomb2 : tr ^ 2 * (1 / (m : ℝ) - 1 / N) ≤ N ^ 2 * ε ^ 2 := by
      have heq : tr ^ 2 * (1 / (m : ℝ) - 1 / N) = tr ^ 2 / (m : ℝ) - tr ^ 2 / N := by ring
      linarith
    have hcomb3 : (N * (d - ε)) ^ 2 * (1 / (2 * (m : ℝ))) ≤ N ^ 2 * ε ^ 2 := by
      calc
        (N * (d - ε)) ^ 2 * (1 / (2 * (m : ℝ)))
            ≤ tr ^ 2 * (1 / (2 * (m : ℝ))) := by
              exact mul_le_mul_of_nonneg_right htr_sq_ge (by positivity)
        _ ≤ tr ^ 2 * (1 / (m : ℝ) - 1 / N) := by
              exact mul_le_mul_of_nonneg_left hinv (sq_nonneg tr)
        _ ≤ N ^ 2 * ε ^ 2 := hcomb2
    have hkey : (d - ε) ^ 2 ≤ 2 * (m : ℝ) * ε ^ 2 := by
      have hN2pos : 0 < N ^ 2 := sq_pos_of_pos hNpos
      have h2mpos : 0 < 2 * (m : ℝ) := by positivity
      have hmul : (N * (d - ε)) ^ 2 ≤ (N ^ 2 * ε ^ 2) * (2 * (m : ℝ)) := by
        have h1 : (N * (d - ε)) ^ 2 / (2 * (m : ℝ)) ≤ N ^ 2 * ε ^ 2 := by
          simpa [div_eq_mul_inv] using hcomb3
        exact (div_le_iff₀ h2mpos).mp h1
      have hmul2 : N ^ 2 * (d - ε) ^ 2 ≤ N ^ 2 * (2 * (m : ℝ) * ε ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul2 hN2pos
    by_contra hlt
    push Not at hlt
    have hε_lt_d4 : ε < d / 4 := by
      have h1 : d / (4 * Real.sqrt (m : ℝ)) ≤ d / 4 :=
        div_le_div_of_nonneg_left (le_of_lt hdpos) (by norm_num) (by linarith)
      linarith
    have hdme_gt : 3 * d / 4 < d - ε := by linarith
    have hsq_gt : (3 * d / 4) ^ 2 < (d - ε) ^ 2 := by
      nlinarith
    have hε_sq_lt : ε ^ 2 < (d / (4 * Real.sqrt (m : ℝ))) ^ 2 := by
      nlinarith
    have hrhs_eq : 2 * (m : ℝ) * (d / (4 * Real.sqrt (m : ℝ))) ^ 2 = 2 * d ^ 2 / 16 := by
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmpos)
      rw [div_pow, mul_pow (4 : ℝ) (Real.sqrt (m : ℝ)) 2, hsq]
      field_simp [hmpos.ne']
      ring
    have h2mε_lt : 2 * (m : ℝ) * ε ^ 2 < 2 * d ^ 2 / 16 := by
      have h1 : 2 * (m : ℝ) * ε ^ 2 < 2 * (m : ℝ) * (d / (4 * Real.sqrt (m : ℝ))) ^ 2 :=
        mul_lt_mul_of_pos_left hε_sq_lt (by positivity)
      linarith
    have h9 : (3 * d / 4) ^ 2 = 9 * d ^ 2 / 16 := by ring
    have hd2 : 0 < d ^ 2 := sq_pos_of_pos hdpos
    linarith

namespace Hole4

abbrev Triples : Finset (Finset (Fin 31)) :=
  (Finset.univ : Finset (Fin 31)).powersetCard 3

lemma sum_powerset_pow_mul_one_sub_pow {α : Type*} [DecidableEq α] (A : Finset α) (x : ℝ) :
    ∑ U ∈ A.powerset, x ^ (A.card - U.card) * (1 - x) ^ U.card = 1 := by
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      rw [Finset.mem_powerset] at hU1
      rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
      exact ha (hU1 (Finset.mem_insert_self a V))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro V1 hV1 V2 hV2 heq
      have h1 : a ∉ V1 := fun h => ha (Finset.mem_powerset.mp hV1 h)
      have h2 : a ∉ V2 := fun h => ha (Finset.mem_powerset.mp hV2 h)
      have her := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hpart1 :
        (∑ U ∈ s.powerset, x ^ ((insert a s).card - U.card) * (1 - x) ^ U.card) =
          x * ∑ U ∈ s.powerset, x ^ (s.card - U.card) * (1 - x) ^ U.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
      rw [Finset.card_insert_of_notMem ha]
      have hsub : s.card + 1 - U.card = (s.card - U.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hpart2 :
        (∑ V ∈ s.powerset,
            x ^ ((insert a s).card - (insert a V).card) * (1 - x) ^ (insert a V).card) =
          (1 - x) * ∑ V ∈ s.powerset, x ^ (s.card - V.card) * (1 - x) ^ V.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV => ?_
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haV]
      have hsub : s.card + 1 - (V.card + 1) = s.card - V.card := by omega
      rw [hsub, pow_succ]
      ring
    rw [hpart1, hpart2, ih]
    ring

lemma pow_sub_card_eq_sum_powerset {α : Type*} [DecidableEq α]
    (A : Finset α) (hA : A.card ≤ 6) (x : ℝ) :
    x ^ (6 - A.card) = ∑ U ∈ A.powerset, x ^ (6 - U.card) * (1 - x) ^ U.card := by
  have h1 := sum_powerset_pow_mul_one_sub_pow A x
  calc
    x ^ (6 - A.card) = x ^ (6 - A.card) * 1 := (mul_one _).symm
    _ = x ^ (6 - A.card) * ∑ U ∈ A.powerset, x ^ (A.card - U.card) * (1 - x) ^ U.card := by
          rw [h1]
    _ = ∑ U ∈ A.powerset, x ^ (6 - A.card) * (x ^ (A.card - U.card) * (1 - x) ^ U.card) := by
          rw [Finset.mul_sum]
    _ = ∑ U ∈ A.powerset, x ^ (6 - U.card) * (1 - x) ^ U.card := by
          refine Finset.sum_congr rfl fun U hU => ?_
          have hUle : U.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

lemma pointwise_gram_lower_bound (v : Triples → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 3 * (1 - x) ^ 3 * (∑ T : Triples, (v T) ^ 2) ≤
      ∑ T1 : Triples, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
  let P : Finset (Finset (Fin 31)) := (Finset.univ : Finset (Fin 31)).powerset
  have hrewrite :
      (∑ T1 : Triples, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card)) =
        ∑ U ∈ P, x ^ (6 - U.card) * (1 - x) ^ U.card *
          (∑ T : Triples, if U ⊆ T.1 then v T else 0) ^ 2 := by
    have hstep1 :
        (∑ T1 : Triples, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card)) =
          ∑ T1 : Triples, ∑ T2 : Triples, ∑ U ∈ P,
            if U ⊆ T1.1 ∩ T2.1 then
              v T1 * v T2 * (x ^ (6 - U.card) * (1 - x) ^ U.card)
            else 0 := by
      refine Finset.sum_congr rfl fun T1 _ => Finset.sum_congr rfl fun T2 _ => ?_
      have hcard1 : T1.1.card = 3 := (Finset.mem_powersetCard.mp T1.2).2
      have hinter_le : (T1.1 ∩ T2.1).card ≤ 6 := by
        have hle : (T1.1 ∩ T2.1).card ≤ T1.1.card := Finset.card_le_card Finset.inter_subset_left
        omega
      rw [pow_sub_card_eq_sum_powerset (T1.1 ∩ T2.1) hinter_le x]
      have hfilt : P.filter (fun U => U ⊆ T1.1 ∩ T2.1) = (T1.1 ∩ T2.1).powerset := by
        ext U
        simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [← hfilt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      split_ifs <;> ring
    rw [hstep1]
    have hswap :
        (∑ T1 : Triples, ∑ T2 : Triples, ∑ U ∈ P,
            if U ⊆ T1.1 ∩ T2.1 then
              v T1 * v T2 * (x ^ (6 - U.card) * (1 - x) ^ U.card)
            else 0) =
          ∑ U ∈ P, ∑ T1 : Triples, ∑ T2 : Triples,
            if U ⊆ T1.1 ∩ T2.1 then
              v T1 * v T2 * (x ^ (6 - U.card) * (1 - x) ^ U.card)
            else 0 := by
      calc
        (∑ T1 : Triples, ∑ T2 : Triples, ∑ U ∈ P,
            if U ⊆ T1.1 ∩ T2.1 then
              v T1 * v T2 * (x ^ (6 - U.card) * (1 - x) ^ U.card)
            else 0)
            = ∑ T1 : Triples, ∑ U ∈ P, ∑ T2 : Triples,
                if U ⊆ T1.1 ∩ T2.1 then
                  v T1 * v T2 * (x ^ (6 - U.card) * (1 - x) ^ U.card)
                else 0 := by
              refine Finset.sum_congr rfl fun T1 _ => ?_
              exact Finset.sum_comm
        _ = ∑ U ∈ P, ∑ T1 : Triples, ∑ T2 : Triples,
              if U ⊆ T1.1 ∩ T2.1 then
                v T1 * v T2 * (x ^ (6 - U.card) * (1 - x) ^ U.card)
              else 0 := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hsq :
        (∑ T : Triples, if U ⊆ T.1 then v T else 0) ^ 2 =
          ∑ T1 : Triples, ∑ T2 : Triples,
            (if U ⊆ T1.1 then v T1 else 0) * (if U ⊆ T2.1 then v T2 else 0) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T1 _ => ?_
      rw [Finset.mul_sum]
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T2 _ => ?_
    by_cases h1 : U ⊆ T1.1 <;> by_cases h2 : U ⊆ T2.1
    · simp only [Finset.subset_inter_iff, h1, h2, and_self, ↓reduceIte]
      ring
    · simp [Finset.subset_inter_iff, h1, h2]
    · simp [Finset.subset_inter_iff, h1, h2]
    · simp [Finset.subset_inter_iff, h1, h2]
  rw [hrewrite]
  have hsub : Triples ⊆ P := by
    intro U _
    exact Finset.mem_powerset.mpr (Finset.subset_univ U)
  have hnonneg :
      ∀ U ∈ P, U ∉ Triples →
        0 ≤ x ^ (6 - U.card) * (1 - x) ^ U.card *
          (∑ T : Triples, if U ⊆ T.1 then v T else 0) ^ 2 := by
    intro U _ _
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    positivity
  have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have htriples :
      (∑ U ∈ Triples, x ^ (6 - U.card) * (1 - x) ^ U.card *
          (∑ T : Triples, if U ⊆ T.1 then v T else 0) ^ 2) =
        x ^ 3 * (1 - x) ^ 3 * (∑ T : Triples, (v T) ^ 2) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_coe_sort Triples
      (fun U => x ^ (6 - U.card) * (1 - x) ^ U.card *
        (∑ T : Triples, if U ⊆ T.1 then v T else 0) ^ 2)]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hUcard : U.1.card = 3 := (Finset.mem_powersetCard.mp U.2).2
    have hsingle : (∑ T : Triples, if U.1 ⊆ T.1 then v T else 0) = v U := by
      rw [Finset.sum_eq_single U]
      · simp
      · intro T _ hne
        rw [if_neg]
        intro hsubUT
        have hTcard : T.1.card = 3 := (Finset.mem_powersetCard.mp T.2).2
        have heq : U.1 = T.1 := Finset.eq_of_subset_of_card_le hsubUT (by omega)
        exact hne (Subtype.ext heq.symm)
      · intro hnot
        exact (hnot (Finset.mem_univ U)).elim
    rw [hUcard, hsingle]
  linarith

lemma gram_pos_of_ne_zero (v : Triples → ℝ) (hv : ∃ T : Triples, v T ≠ 0) :
    0 < ∑ T1 : Triples, ∑ T2 : Triples,
      v T1 * v T2 * (1 / ((7 - (T1.1 ∩ T2.1).card : ℕ) : ℝ)) := by
  have hint_eq :
      (∑ T1 : Triples, ∑ T2 : Triples,
          v T1 * v T2 * (1 / ((7 - (T1.1 ∩ T2.1).card : ℕ) : ℝ))) =
        ∫ x in (0 : ℝ)..1,
          ∑ T1 : Triples, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
    have hterm : ∀ T1 T2 : Triples,
        v T1 * v T2 * (1 / ((7 - (T1.1 ∩ T2.1).card : ℕ) : ℝ)) =
          ∫ x in (0 : ℝ)..1, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
      intro T1 T2
      have hcard1 : T1.1.card = 3 := (Finset.mem_powersetCard.mp T1.2).2
      have hinter_le : (T1.1 ∩ T2.1).card ≤ 3 := by
        have hle : (T1.1 ∩ T2.1).card ≤ T1.1.card := Finset.card_le_card Finset.inter_subset_left
        omega
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hne0 : 6 - (T1.1 ∩ T2.1).card + 1 ≠ 0 := by omega
      simp only [one_pow, zero_pow hne0, sub_zero]
      have hidx : 6 - (T1.1 ∩ T2.1).card + 1 = 7 - (T1.1 ∩ T2.1).card := by omega
      congr 1
      rw [← hidx]
      push_cast
      rfl
    calc
      (∑ T1 : Triples, ∑ T2 : Triples,
          v T1 * v T2 * (1 / ((7 - (T1.1 ∩ T2.1).card : ℕ) : ℝ)))
          = ∑ T1 : Triples, ∑ T2 : Triples,
              ∫ x in (0 : ℝ)..1, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
            refine Finset.sum_congr rfl fun T1 _ => Finset.sum_congr rfl fun T2 _ => hterm T1 T2
      _ = ∑ T1 : Triples,
            ∫ x in (0 : ℝ)..1, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
            refine Finset.sum_congr rfl fun T1 _ => ?_
            rw [← intervalIntegral.integral_finsetSum]
            intro T2 _
            exact Continuous.intervalIntegrable (by fun_prop) 0 1
      _ = ∫ x in (0 : ℝ)..1,
            ∑ T1 : Triples, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
            rw [← intervalIntegral.integral_finsetSum]
            intro T1 _
            exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hint_eq]
  have hmono :
      (∫ x in (0 : ℝ)..1, x ^ 3 * (1 - x) ^ 3 * (∑ T : Triples, (v T) ^ 2)) ≤
        ∫ x in (0 : ℝ)..1,
          ∑ T1 : Triples, ∑ T2 : Triples, v T1 * v T2 * x ^ (6 - (T1.1 ∩ T2.1).card) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) ?_
    intro x hx
    exact pointwise_gram_lower_bound v hx.1 hx.2
  have hbeta :
      (∫ x in (0 : ℝ)..1, x ^ 3 * (1 - x) ^ 3 * (∑ T : Triples, (v T) ^ 2)) =
        (1 / 140 : ℝ) * (∑ T : Triples, (v T) ^ 2) := by
    rw [intervalIntegral.integral_mul_const, integral_pow_mul_one_sub_pow 3 3]
    norm_num [Nat.factorial]
  have hsum_pos : 0 < ∑ T : Triples, (v T) ^ 2 := by
    rcases hv with ⟨T₀, hT₀⟩
    refine Finset.sum_pos' (fun T _ => sq_nonneg (v T)) ?_
    exact ⟨T₀, Finset.mem_univ T₀, sq_pos_of_ne_zero hT₀⟩
  linarith

end Hole4

lemma hole_840_obstruction (r : Fin 840 → Option (Fin 31) ≃ Fin 32) :
    ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
      ∃ a ∈ S, ∃ d ∈ S,
        1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d| := by
  by_contra hcontra
  push Not at hcontra
  let rank : Fin 840 → Option (Fin 31) → ℕ := fun i y => (r i y).val
  have hinj : ∀ i : Fin 840, Function.Injective (rank i) := by
    intro i y1 y2 h
    exact (r i).injective (Fin.ext h)
  have hwins :
      ∀ S : Finset (Option (Fin 31)), none ∈ S → 4 ≤ S.card → S.card ≤ 7 →
        wins rank S none = 840 / (S.card : ℝ) := by
    intro S hnone h4 h7
    have hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ 1 :=
      hcontra S hnone h4 h7
    have hS : S.Nonempty := ⟨none, hnone⟩
    have hcases : S.card = 4 ∨ S.card = 5 ∨ S.card = 6 ∨ S.card = 7 := by omega
    rcases hcases with hc | hc | hc | hc
    · have hq := wins_eq_avg_of_gap_one_dvd rank hinj hS (q := 210) (by simp [hc]) hbal none hnone
      rw [hq, hc]; norm_num
    · have hq := wins_eq_avg_of_gap_one_dvd rank hinj hS (q := 168) (by simp [hc]) hbal none hnone
      rw [hq, hc]; norm_num
    · have hq := wins_eq_avg_of_gap_one_dvd rank hinj hS (q := 140) (by simp [hc]) hbal none hnone
      rw [hq, hc]; norm_num
    · have hq := wins_eq_avg_of_gap_one_dvd rank hinj hS (q := 120) (by simp [hc]) hbal none hnone
      rw [hq, hc]; norm_num
  let u : Hole4.Triples → (Fin 840 → ℝ) :=
    fun T i => if ∀ x ∈ T.1, rank i none < rank i (some x) then 1 else 0
  have hnot_li : ¬ LinearIndependent ℝ u := by
    intro hli
    have hle : Fintype.card Hole4.Triples ≤ Module.finrank ℝ (Fin 840 → ℝ) :=
      hli.fintype_card_le_finrank
    have hrank : Module.finrank ℝ (Fin 840 → ℝ) = 840 := Module.finrank_fin_fun ℝ
    have hcard : Fintype.card Hole4.Triples = 4495 := by
      rw [Fintype.card_coe]
      change ((Finset.univ : Finset (Fin 31)).powersetCard 3).card = 4495
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    omega
  obtain ⟨v, hv_sum, hv_ne⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  have hgram_zero :
      ∑ T1 : Hole4.Triples, ∑ T2 : Hole4.Triples,
        v T1 * v T2 * (∑ i : Fin 840, u T1 i * u T2 i) = 0 := by
    have hrow : ∀ i : Fin 840, ∑ T : Hole4.Triples, v T * u T i = 0 := by
      intro i
      have hi := congr_fun hv_sum i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hsq0 : ∑ i : Fin 840, (∑ T : Hole4.Triples, v T * u T i) ^ 2 = 0 := by
      simp_rw [hrow]
      simp
    have hexpand :
        (∑ i : Fin 840, (∑ T : Hole4.Triples, v T * u T i) ^ 2) =
          ∑ T1 : Hole4.Triples, ∑ T2 : Hole4.Triples,
            v T1 * v T2 * (∑ i : Fin 840, u T1 i * u T2 i) := by
      calc
        (∑ i : Fin 840, (∑ T : Hole4.Triples, v T * u T i) ^ 2)
            = ∑ i : Fin 840, ∑ T1 : Hole4.Triples, ∑ T2 : Hole4.Triples,
                (v T1 * v T2) * (u T1 i * u T2 i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun T1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T2 _ => ?_
              ring
        _ = ∑ T1 : Hole4.Triples, ∑ i : Fin 840, ∑ T2 : Hole4.Triples,
              (v T1 * v T2) * (u T1 i * u T2 i) := Finset.sum_comm
        _ = ∑ T1 : Hole4.Triples, ∑ T2 : Hole4.Triples, ∑ i : Fin 840,
              (v T1 * v T2) * (u T1 i * u T2 i) := by
              refine Finset.sum_congr rfl fun T1 _ => Finset.sum_comm
        _ = ∑ T1 : Hole4.Triples, ∑ T2 : Hole4.Triples,
              v T1 * v T2 * (∑ i : Fin 840, u T1 i * u T2 i) := by
              refine Finset.sum_congr rfl fun T1 _ => Finset.sum_congr rfl fun T2 _ => ?_
              rw [Finset.mul_sum]
    linarith
  have hinner : ∀ T1 T2 : Hole4.Triples,
      (∑ i : Fin 840, u T1 i * u T2 i) =
        840 * (1 / ((7 - (T1.1 ∩ T2.1).card : ℕ) : ℝ)) := by
    intro T1 T2
    let S : Finset (Option (Fin 31)) := insert none ((T1.1 ∪ T2.1).image some)
    have hnone : none ∈ S := Finset.mem_insert_self none _
    have hnotmem : none ∉ (T1.1 ∪ T2.1).image some := by
      simp
    have hcard1 : T1.1.card = 3 := (Finset.mem_powersetCard.mp T1.2).2
    have hcard2 : T2.1.card = 3 := (Finset.mem_powersetCard.mp T2.2).2
    have hunion : (T1.1 ∪ T2.1).card + (T1.1 ∩ T2.1).card = 6 := by
      have h := Finset.card_union_add_card_inter T1.1 T2.1
      omega
    have hinter_le : (T1.1 ∩ T2.1).card ≤ 3 := by
      have hle : (T1.1 ∩ T2.1).card ≤ T1.1.card := Finset.card_le_card Finset.inter_subset_left
      omega
    have hScard : S.card = 7 - (T1.1 ∩ T2.1).card := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ (Option.some_injective _)]
      omega
    have h4 : 4 ≤ S.card := by omega
    have h7 : S.card ≤ 7 := by omega
    have hmatch : (∑ i : Fin 840, u T1 i * u T2 i) = wins rank S none := by
      classical
      unfold wins
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [u]
      have hiff :
          ((∀ x ∈ T1.1, rank i none < rank i (some x)) ∧
              (∀ x ∈ T2.1, rank i none < rank i (some x))) ↔
            ∀ b ∈ S.erase none, rank i none < rank i b := by
        constructor
        · rintro ⟨h1, h2⟩ b hb
          rw [Finset.mem_erase] at hb
          have hb_im : b ∈ (T1.1 ∪ T2.1).image some := by
            rcases Finset.mem_insert.mp hb.2 with rfl | hb_im
            · exact (hb.1 rfl).elim
            · exact hb_im
          rcases Finset.mem_image.mp hb_im with ⟨x, hx, rfl⟩
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact h1 x hx1
          · exact h2 x hx2
        · intro h
          refine ⟨fun x hx => h (some x) ?_, fun x hx => h (some x) ?_⟩
          · rw [Finset.mem_erase]
            exact ⟨Option.some_ne_none x,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_union_left _ hx))⟩
          · rw [Finset.mem_erase]
            exact ⟨Option.some_ne_none x,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_union_right _ hx))⟩
      by_cases h1 : ∀ x ∈ T1.1, rank i none < rank i (some x)
      · by_cases h2 : ∀ x ∈ T2.1, rank i none < rank i (some x)
        · have hR : ∀ b ∈ S.erase none, rank i none < rank i b := hiff.mp ⟨h1, h2⟩
          rw [if_pos h1, if_pos h2, if_pos hR, mul_one]
        · have hR : ¬ ∀ b ∈ S.erase none, rank i none < rank i b := fun h => h2 (hiff.mpr h).2
          rw [if_pos h1, if_neg h2, if_neg hR, mul_zero]
      · have hR : ¬ ∀ b ∈ S.erase none, rank i none < rank i b := fun h => h1 (hiff.mpr h).1
        rw [if_neg h1, if_neg hR, zero_mul]
    rw [hmatch, hwins S hnone h4 h7, hScard]
    ring
  have hscaled_zero :
      840 * (∑ T1 : Hole4.Triples, ∑ T2 : Hole4.Triples,
        v T1 * v T2 * (1 / ((7 - (T1.1 ∩ T2.1).card : ℕ) : ℝ))) = 0 := by
    rw [← hgram_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T2 _ => ?_
    rw [hinner T1 T2]
    ring
  have hpos := Hole4.gram_pos_of_ne_zero v hv_ne
  linarith

end MO110769

theorem OMA.solution : type_of% @OMA.S_mo_110769.main := by
  refine ⟨MO110769.part1_build, ?_, ?_, ?_, MO110769.part5_opposite⟩
  · intro r
    exact ⟨MO110769.hole_violation_1_2 r, MO110769.hole_violation_29_1 r⟩
  · intro b t m hm hchoose r g hbal
    exact MO110769.hole_general_lower_bound b t m hm hchoose r g hbal
  · intro r
    exact MO110769.hole_840_obstruction r

