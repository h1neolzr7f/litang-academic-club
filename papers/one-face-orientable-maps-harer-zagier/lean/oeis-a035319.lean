import OMAStatements.S_oeis_a035319
import Mathlib

namespace OMA.P_oeis_a035319

open Equiv Equiv.Perm Finset OMA.S_oeis_a035319

/-! ### Part 1: Fixed-point-free involutions and odd double factorials -/

def FPFInvol (m : ℕ) : Type :=
  { α : Perm (Fin m) // α * α = 1 ∧ ∀ x, α x ≠ x }

instance (m : ℕ) : Fintype (FPFInvol m) :=
  inferInstanceAs (Fintype { α : Perm (Fin m) // α * α = 1 ∧ ∀ x, α x ≠ x })

private lemma invol_symm {m : ℕ} {α : Perm (Fin m)} (h : α * α = 1) (x : Fin m) :
    α (α x) = x := by
  have := congrArg (fun f : Perm (Fin m) => f x) h
  simpa [Perm.mul_apply] using this

private def restEquiv {n : ℕ} (y : Fin (n + 1)) :
    Fin n ≃ { x : Fin (n + 2) // x ≠ 0 ∧ x ≠ ((finSuccAboveEquiv (0 : Fin (n + 2))) y).1 } where
  toFun i :=
    ⟨((finSuccAboveEquiv (0 : Fin (n + 2))) (finSuccAboveEquiv y i).1).1,
      ((finSuccAboveEquiv (0 : Fin (n + 2))) (finSuccAboveEquiv y i).1).2,
      fun heq => by
        have hsub : (finSuccAboveEquiv (0 : Fin (n + 2))) (finSuccAboveEquiv y i).1 =
            (finSuccAboveEquiv (0 : Fin (n + 2))) y := Subtype.ext heq
        have h1 : (finSuccAboveEquiv y i).1 = y :=
          (finSuccAboveEquiv (0 : Fin (n + 2))).injective hsub
        exact (finSuccAboveEquiv y i).2 h1⟩
  invFun x :=
    (finSuccAboveEquiv y).symm
      ⟨(finSuccAboveEquiv (0 : Fin (n + 2))).symm ⟨x.1, x.2.1⟩, fun heq => by
        apply x.2.2
        have h1 := congrArg (fun t => ((finSuccAboveEquiv (0 : Fin (n + 2))) t).1) heq
        simpa using h1⟩
  left_inv i := by ext; simp
  right_inv x := by ext; simp

private lemma fpf_mem_iff {m : ℕ} [NeZero m] (α : FPFInvol m) (a : Fin m) (ha : a = α.1 0) (x : Fin m) :
    (x ≠ 0 ∧ x ≠ a) ↔ (α.1 x ≠ 0 ∧ α.1 x ≠ a) := by
  subst ha
  constructor
  · rintro ⟨hx0, hxa⟩
    refine ⟨fun h => hxa ?_, fun h => hx0 ?_⟩
    · have := congrArg α.1 h; rw [invol_symm α.2.1] at this; exact this
    · have := congrArg α.1 h; rw [invol_symm α.2.1, invol_symm α.2.1] at this; exact this
  · rintro ⟨hx0, hxa⟩
    refine ⟨fun h => hxa ?_, fun h => hx0 ?_⟩
    · rw [h]
    · rw [h, invol_symm α.2.1]

open Classical in
private noncomputable def fpfPair (k : ℕ) (y : Fin (2 * k + 1)) (β : FPFInvol (2 * k)) :
    FPFInvol (2 * k + 2) :=
  let a := ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1
  have ha0 : a ≠ 0 := ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).2
  let subβ : Perm { x : Fin (2 * k + 2) // x ≠ 0 ∧ x ≠ a } := Equiv.permCongr (restEquiv y) β.1
  let αp : Perm (Fin (2 * k + 2)) := Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ
  have hdisj : Disjoint (Equiv.swap 0 a) (Equiv.Perm.ofSubtype subβ) := by
    intro x
    by_cases hx0 : x = 0
    · right; subst hx0; exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
    · by_cases hxa : x = a
      · right; subst hxa; exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
      · left; simp [Equiv.swap_apply_of_ne_of_ne hx0 hxa]
  have hsub2 : subβ * subβ = 1 := by
    ext ⟨x, hx⟩; simp [subβ, invol_symm β.2.1]
  have hα2 : αp * αp = 1 := by
    dsimp only [αp]
    have h1 : Equiv.swap 0 a * Equiv.swap 0 a = 1 := Equiv.swap_mul_self 0 a
    have h2 : Equiv.Perm.ofSubtype subβ * Equiv.Perm.ofSubtype subβ = 1 := by
      rw [← Equiv.Perm.ofSubtype.map_mul, hsub2, Equiv.Perm.ofSubtype.map_one]
    calc (Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ) * (Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ)
        = Equiv.swap 0 a * (Equiv.Perm.ofSubtype subβ * Equiv.swap 0 a) * Equiv.Perm.ofSubtype subβ := by
            simp only [mul_assoc]
      _ = Equiv.swap 0 a * (Equiv.swap 0 a * Equiv.Perm.ofSubtype subβ) * Equiv.Perm.ofSubtype subβ := by
            rw [hdisj.commute.eq]
      _ = (Equiv.swap 0 a * Equiv.swap 0 a) * (Equiv.Perm.ofSubtype subβ * Equiv.Perm.ofSubtype subβ) := by
            simp only [mul_assoc]
      _ = 1 := by rw [h1, h2, mul_one]
  have hαne : ∀ x, αp x ≠ x := by
    intro x
    dsimp only [αp]
    by_cases hx0 : x = 0
    · subst hx0
      rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_left]
      exact ha0
    · by_cases hxa : x = a
      · subst hxa
        rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_right]
        exact ha0.symm
      · have hxmem : x ≠ 0 ∧ x ≠ a := ⟨hx0, hxa⟩
        have hsub : subβ ⟨x, hxmem⟩ ≠ ⟨x, hxmem⟩ := by
          intro h
          have := congrArg (restEquiv y).symm h
          simp only [subβ, Equiv.permCongr_apply, Equiv.symm_apply_apply] at this
          exact β.2.2 ((restEquiv y).symm ⟨x, hxmem⟩) this
        rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ 0 ∧ z ≠ a) subβ hxmem]
        have hmem2 := (subβ ⟨x, hxmem⟩).2
        rw [Equiv.swap_apply_of_ne_of_ne hmem2.1 hmem2.2]
        intro h; exact hsub (Subtype.ext h)
  ⟨αp, hα2, hαne⟩

open Classical in
private lemma fpfPair_zero (k : ℕ) (y : Fin (2 * k + 1)) (β : FPFInvol (2 * k)) :
    (fpfPair k y β).1 0 = ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 := by
  dsimp only [fpfPair]
  rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_left]

open Classical in
private lemma fpfPair_a (k : ℕ) (y : Fin (2 * k + 1)) (β : FPFInvol (2 * k)) :
    (fpfPair k y β).1 ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 = 0 := by
  dsimp only [fpfPair]
  rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_right]

open Classical in
private lemma fpfPair_rest (k : ℕ) (y : Fin (2 * k + 1)) (β : FPFInvol (2 * k)) (i : Fin (2 * k)) :
    (fpfPair k y β).1 ((restEquiv y i).1) = ((restEquiv y (β.1 i)).1) := by
  dsimp only [fpfPair]
  set a := ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1
  have hi : (restEquiv y i).1 ≠ 0 ∧ (restEquiv y i).1 ≠ a := (restEquiv y i).2
  rw [Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ 0 ∧ z ≠ a)
    (Equiv.permCongr (restEquiv y) β.1) hi]
  have hi2 : (Equiv.permCongr (restEquiv y) β.1 ⟨(restEquiv y i).1, hi⟩) = restEquiv y (β.1 i) := by
    change restEquiv y (β.1 ((restEquiv y).symm ⟨(restEquiv y i).1, hi⟩)) = restEquiv y (β.1 i)
    have hsub : (⟨(restEquiv y i).1, hi⟩ : { x // x ≠ 0 ∧ x ≠ a }) = restEquiv y i := Subtype.ext rfl
    rw [hsub, (restEquiv y).symm_apply_apply]
  rw [hi2]
  have h2 := (restEquiv y (β.1 i)).2
  exact Equiv.swap_apply_of_ne_of_ne h2.1 h2.2

open Classical in
private noncomputable def fpfUnpair (k : ℕ) (α : FPFInvol (2 * k + 2)) :
    Fin (2 * k + 1) × FPFInvol (2 * k) :=
  let a := α.1 0
  have ha0 : a ≠ 0 := α.2.2 0
  let y : Fin (2 * k + 1) := (finSuccAboveEquiv (0 : Fin (2 * k + 2))).symm ⟨a, ha0⟩
  have hy : ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 = a := by simp [y]
  have hmem : ∀ x, (x ≠ 0 ∧ x ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1) ↔
      (α.1 x ≠ 0 ∧ α.1 x ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1) := by
    intro x; rw [hy]; exact fpf_mem_iff α a rfl x
  let βp : Perm (Fin (2 * k)) :=
    (Equiv.permCongr (restEquiv y).symm) (α.1.subtypePerm fun x => (hmem x).symm)
  have hβinv : βp * βp = 1 := by
    ext i
    simp only [βp, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
      Equiv.Perm.subtypePerm_apply, Equiv.apply_symm_apply, invol_symm α.2.1, Perm.one_apply]
    have hsub : ∀ h2, (restEquiv y).symm ⟨(restEquiv y i).1, h2⟩ = i := fun h2 => by
      have : (⟨(restEquiv y i).1, h2⟩ :
          { z // z ≠ 0 ∧ z ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 }) =
          restEquiv y i := Subtype.ext rfl
      rw [this, (restEquiv y).symm_apply_apply]
    rw [hsub]
  have hβne : ∀ i, βp i ≠ i := by
    intro i hi
    have := congrArg (restEquiv y) hi
    simp only [βp, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply] at this
    exact α.2.2 (restEquiv y i).1 (congrArg Subtype.val this)
  (y, ⟨βp, hβinv, hβne⟩)

open Classical in
private lemma fpfUnpair_fst (k : ℕ) (α : FPFInvol (2 * k + 2)) :
    ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) (fpfUnpair k α).1).1 = α.1 0 := by
  dsimp only [fpfUnpair]; simp

open Classical in
private lemma fpfUnpair_snd_apply (k : ℕ) (α : FPFInvol (2 * k + 2)) (i : Fin (2 * k)) :
    (restEquiv (fpfUnpair k α).1 ((fpfUnpair k α).2.1 i)).1 =
      α.1 (restEquiv (fpfUnpair k α).1 i).1 := by
  dsimp only [fpfUnpair]
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.subtypePerm_apply]
  exact congrArg Subtype.val ((restEquiv _).apply_symm_apply _)

open Classical in
private noncomputable def fpfSuccEquiv (k : ℕ) :
    FPFInvol (2 * k + 2) ≃ Fin (2 * k + 1) × FPFInvol (2 * k) where
  toFun := fpfUnpair k
  invFun p := fpfPair k p.1 p.2
  left_inv α := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    set y := (fpfUnpair k α).1
    set β := (fpfUnpair k α).2
    have hy : ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 = α.1 0 := fpfUnpair_fst k α
    have hβ_apply : ∀ i : Fin (2 * k), (restEquiv y (β.1 i)).1 = α.1 (restEquiv y i).1 :=
      fpfUnpair_snd_apply k α
    change (fpfPair k y β).1 x = α.1 x
    by_cases hx0 : x = 0
    · subst hx0; rw [fpfPair_zero, hy]
    · by_cases hxa : x = α.1 0
      · subst hxa; conv_lhs => rw [← hy, fpfPair_a]
        exact (invol_symm α.2.1 0).symm
      · have hxmem : x ≠ 0 ∧ x ≠ ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 := by
          rw [hy]; exact ⟨hx0, hxa⟩
        set i := (restEquiv y).symm ⟨x, hxmem⟩
        have hxi : (restEquiv y i).1 = x :=
          congrArg Subtype.val ((restEquiv y).apply_symm_apply ⟨x, hxmem⟩)
        rw [← hxi, fpfPair_rest, hβ_apply, hxi]
  right_inv p := by
    rcases p with ⟨y, β⟩
    set α := fpfPair k y β
    have hy0 : α.1 0 = ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) y).1 := fpfPair_zero k y β
    have hy_eq : (fpfUnpair k α).1 = y := by
      apply (finSuccAboveEquiv (0 : Fin (2 * k + 2))).injective
      apply Subtype.ext
      rw [fpfUnpair_fst k α, hy0]
    apply Prod.ext hy_eq
    apply Subtype.ext
    apply Perm.ext
    intro i
    have hL : (restEquiv (fpfUnpair k α).1 ((fpfUnpair k α).2.1 i)).1 =
        α.1 (restEquiv (fpfUnpair k α).1 i).1 := fpfUnpair_snd_apply k α i
    rw [hy_eq, fpfPair_rest] at hL
    exact (restEquiv y).injective (Subtype.ext hL)

open Classical in
private lemma sign_fpfInvol : ∀ (k : ℕ) (α : FPFInvol (2 * k)), Perm.sign α.1 = (-1 : ℤˣ) ^ k
  | 0, α => by
    have h0 : α.1 = 1 := by ext x; exact Fin.elim0 (Fin.cast (by decide) x)
    simp [h0]
  | k + 1, α => by
    set p := fpfSuccEquiv k α
    have hα : α.1 = (fpfPair k p.1 p.2).1 := congrArg Subtype.val ((fpfSuccEquiv k).left_inv α).symm
    rw [hα]
    dsimp only [fpfPair]
    rw [Perm.sign_mul, Perm.sign_swap ((finSuccAboveEquiv (0 : Fin (2 * k + 2))) p.1).2.symm,
      Perm.sign_ofSubtype, Perm.sign_permCongr, sign_fpfInvol k p.2, pow_succ']

private lemma sign_fpfInvol_of_eq {m k : ℕ} (hm : m = 2 * k) (α : FPFInvol m) :
    Perm.sign α.1 = (-1 : ℤˣ) ^ k := by
  subst hm; exact sign_fpfInvol k α

private lemma oddDoubleFact_two_mul_succ (k : ℕ) :
    oddDoubleFact (2 * (k + 1) - 1) = (2 * k + 1) * oddDoubleFact (2 * k - 1) := by
  rcases k with _ | k
  · simp only [oddDoubleFact, mul_zero, zero_add, mul_one,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    simp
  · have h1 : 2 * (k + 1 + 1) - 1 + 1 = 2 * (k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
    simp only [oddDoubleFact, h1, h2, Finset.prod_range_succ]
    have heven : ¬ Odd (2 * (k + 1)) := by simp
    have hodd' : Odd (2 * (k + 1) + 1) := ⟨k + 1, by ring⟩
    simp [heven, hodd']
    ring

private lemma card_fpfInvol : ∀ k : ℕ, Nat.card (FPFInvol (2 * k)) = oddDoubleFact (2 * k - 1)
  | 0 => by
    have hsub : Subsingleton (FPFInvol 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have hinh : Inhabited (FPFInvol 0) := ⟨⟨1, by simp, fun x => x.elim0⟩⟩
    have hcard1 : Nat.card (FPFInvol 0) = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨default, fun a => hsub.elim a default⟩
    change Nat.card (FPFInvol 0) = oddDoubleFact 0
    rw [hcard1]; simp [oddDoubleFact]
  | k + 1 => by
    have heq : Nat.card (FPFInvol (2 * k + 2)) = Nat.card (Fin (2 * k + 1) × FPFInvol (2 * k)) :=
      Nat.card_congr (fpfSuccEquiv k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, heq, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_fin, card_fpfInvol k, ← oddDoubleFact_two_mul_succ k]
    rfl

private lemma oddDoubleFact_mul_pow_fact :
    ∀ k : ℕ, oddDoubleFact (2 * k - 1) * (2 ^ k * k.factorial) = (2 * k).factorial
  | 0 => by simp [oddDoubleFact]
  | k + 1 => by
    rw [oddDoubleFact_two_mul_succ k, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), pow_succ, Nat.factorial_succ k]
    have ih := oddDoubleFact_mul_pow_fact k
    calc ((2 * k + 1) * oddDoubleFact (2 * k - 1)) * (2 ^ k * 2 * ((k + 1) * k.factorial))
        = (oddDoubleFact (2 * k - 1) * (2 ^ k * k.factorial)) * (2 * (k + 1) * (2 * k + 1)) := by ring
      _ = (2 * k).factorial * (2 * (k + 1) * (2 * k + 1)) := by rw [ih]
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

/-! ### Part 2: Sign, orbit count, and drops -/

private lemma sign_perm_eq {α : Type*} [DecidableEq α] [Fintype α] (s : Perm α) :
    Perm.sign s = (-1 : ℤˣ) ^ (s.support.card + s.cycleFactorsFinset.card) := by
  refine Perm.cycle_induction_on (P := fun p : Perm α =>
      Perm.sign p = (-1 : ℤˣ) ^ (p.support.card + p.cycleFactorsFinset.card)) s ?_ ?_ ?_
  · simp
  · intro σ hσ
    rw [hσ.sign, hσ.cycleFactorsFinset_eq_singleton, Finset.card_singleton, pow_add, pow_one,
      mul_comm, neg_one_mul]
  · intro σ τ hd _ hσ hτ
    rw [Perm.sign_mul, hσ, hτ, hd.support_mul, Finset.card_union_of_disjoint hd.disjoint_support,
      hd.cycleFactorsFinset_mul_eq_union, Finset.card_union_of_disjoint hd.disjoint_cycleFactorsFinset]
    simp only [pow_add]
    ac_rfl

def FullCycle {N : ℕ} (r : Perm (Fin N)) : Prop :=
  r.IsCycle ∧ ∀ x, r x ≠ x

def orbitCount {N : ℕ} (s : Perm (Fin N)) : ℕ :=
  (Finset.univ \ s.support).card + s.cycleFactorsFinset.card

private lemma orbitCount_odd (g : ℕ) (α : FPFInvol (4 * (g + 1)))
    (r : Perm (Fin (4 * (g + 1)))) (hr : FullCycle r) :
    Odd (orbitCount (α.1 * r)) := by
  set s := α.1 * r
  have hαsign : Perm.sign α.1 = 1 := by
    rw [sign_fpfInvol_of_eq (show 4 * (g + 1) = 2 * (2 * (g + 1)) by ring) α]
    simp
  have hrsup : r.support = Finset.univ := by
    ext x; simp [Perm.mem_support, hr.2 x]
  have hrsign : Perm.sign r = -1 := by
    rw [hr.1.sign, hrsup, Finset.card_univ, Fintype.card_fin]
    have hev : Even (4 * (g + 1)) := ⟨2 * (g + 1), by ring⟩
    simp [hev.neg_one_pow]
  have hssign : Perm.sign s = -1 := by
    simp [s, Perm.sign_mul, hαsign, hrsign]
  rw [sign_perm_eq s] at hssign
  have hodd1 : Odd (s.support.card + s.cycleFactorsFinset.card) := by
    rcases Nat.even_or_odd (s.support.card + s.cycleFactorsFinset.card) with ⟨m, hm⟩ | ho
    · exfalso
      rw [hm, ← two_mul, pow_mul] at hssign
      simp at hssign
    · exact ho
  have hcard : (Finset.univ \ s.support).card + s.support.card = 4 * (g + 1) := by
    have hle : s.support ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hle
    simpa [Fintype.card_fin] using this
  obtain ⟨k, hk⟩ := hodd1
  refine ⟨k + 2 * (g + 1) - s.support.card, ?_⟩
  have hle : s.support.card ≤ 4 * (g + 1) := by
    simpa [Fintype.card_fin] using Finset.card_le_univ s.support
  dsimp only [orbitCount]
  omega

private lemma orbitCount_eq_one_iff {N : ℕ} (hN : 2 ≤ N) (s : Perm (Fin N)) :
    orbitCount s = 1 ↔ FullCycle s := by
  constructor
  · intro h
    dsimp only [orbitCount] at h
    rcases Nat.eq_zero_or_pos s.cycleFactorsFinset.card with hc | hc
    · rw [hc, add_zero] at h
      have hcy : s.cycleFactorsFinset = ∅ := Finset.card_eq_zero.mp hc
      rw [Perm.cycleFactorsFinset_eq_empty_iff] at hcy
      rw [hcy, Perm.support_one, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin] at h
      omega
    · have hc1 : s.cycleFactorsFinset.card = 1 := by omega
      have hs0 : (Finset.univ \ s.support).card = 0 := by omega
      have hsup : s.support = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hs0
        exact Finset.Subset.antisymm (Finset.subset_univ _) hs0
      have hne : ∀ x, s x ≠ x := fun x => by
        have hx : x ∈ s.support := by rw [hsup]; exact Finset.mem_univ x
        exact Perm.mem_support.mp hx
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc1
      rw [Perm.cycleFactorsFinset_eq_singleton_iff] at hc_eq
      exact ⟨hc_eq.1, hne⟩
  · intro ⟨hcyc, hne⟩
    have hsup : s.support = Finset.univ := by
      ext x; simp [Perm.mem_support, hne x]
    dsimp only [orbitCount]
    rw [hsup, Finset.sdiff_self, Finset.card_empty, zero_add, hcyc.cycleFactorsFinset_eq_singleton,
      Finset.card_singleton]

def drops {N : ℕ} [NeZero N] (α : Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun τ : Fin N => τ ≠ 0 ∧ τ < (α * finRotate N)⁻¹ τ)

private lemma card_drops (g : ℕ) (α : MapInvol g) :
    (drops α.1).card = 2 * (g + 1) := by
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  set S₂ : Finset (Fin (4 * (g + 1))) := Finset.univ.filter (fun y => y < α.1 y)
  have hS₂_card : 2 * S₂.card = 4 * (g + 1) := by
    set S₁ : Finset (Fin (4 * (g + 1))) := Finset.univ.filter (fun y => α.1 y < y)
    have hbij : S₁.card = S₂.card := by
      refine Finset.card_bij (fun y _ => α.1 y) ?_ ?_ ?_
      · intro y hy
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [invol_symm α.2.1]; exact hy
      · intro a _ b _ h; exact α.1.injective h
      · intro y hy
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨α.1 y, ?_, invol_symm α.2.1 y⟩
        rw [invol_symm α.2.1]; exact hy
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext y
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (α.1 y) y with h | h | h
      · exact Or.inl h
      · exact absurd h (α.2.2.1 y)
      · exact Or.inr h
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact absurd (lt_trans hy1 hy2) (lt_irrefl (α.1 y))
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hbij] at htot
    omega
  have hS₂_val : S₂.card = 2 * (g + 1) := by omega
  have hinv_eq : ∀ τ : Fin (4 * (g + 1)), (α.1 * finRotate (4 * (g + 1)))⁻¹ τ = α.1 τ - 1 := by
    intro τ
    rw [_root_.mul_inv_rev, Perm.mul_apply, inv_eq_of_mul_eq_one_right α.2.1]
    simp [finRotate_symm_apply]
  have h0S₂ : (0 : Fin (4 * (g + 1))) ∈ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.pos_of_ne_zero (α.2.2.1 0)
  have hα0_not_S₂ : α.1 0 ∉ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [invol_symm α.2.1]; exact Fin.zero_le _
  have hdrops_eq : drops α.1 = insert (α.1 0) (S₂.erase 0) := by
    ext τ
    simp only [drops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, S₂]
    by_cases hτα : τ = α.1 0
    · subst hτα
      simp only [invol_symm α.2.1, true_or, iff_true, hinv_eq]
      refine ⟨α.2.2.1 0, ?_⟩
      have h01 : (0 : Fin (4 * (g + 1))) - 1 = ⟨4 * (g + 1) - 1, by omega⟩ := by
        refine (eq_sub_of_add_eq ?_).symm
        ext
        have h1 : (1 : Fin (4 * (g + 1))).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, h1, Fin.val_zero]
        change (4 * (g + 1) - 1 + 1) % (4 * (g + 1)) = 0
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [h01, Fin.lt_def]
      have hne_last : α.1 0 ≠ ⟨4 * (g + 1) - 1, by omega⟩ := by
        intro h
        apply α.2.2.2.2 ⟨4 * (g + 1) - 1, by omega⟩
        rw [Perm.mul_apply, show finRotate (4 * (g + 1)) ⟨4 * (g + 1) - 1, by omega⟩ = 0 from
          finRotate_last, ← h]
      have hle : (α.1 0).val ≤ 4 * (g + 1) - 1 := Nat.le_pred_of_lt (α.1 0).isLt
      exact lt_of_le_of_ne hle (fun hval => hne_last (Fin.ext hval))
    · have hατ0 : α.1 τ ≠ 0 := fun h => hτα (by
        have := congrArg α.1 h; rw [invol_symm α.2.1] at this; exact this)
      have hne_step : α.1 τ - 1 ≠ τ := fun h => by
        apply α.2.2.2.2 τ
        have := congrArg (· + 1) h
        simp only [sub_add_cancel] at this
        rw [Perm.mul_apply, finRotate_apply]
        have := congrArg α.1 this
        rw [invol_symm α.2.1] at this
        exact this.symm
      have hval1 : (α.1 τ - 1).val = (α.1 τ).val - 1 := Fin.val_sub_one_of_ne_zero hατ0
      rw [hinv_eq]
      constructor
      · rintro ⟨hτ0, hlt⟩
        right
        refine ⟨hτ0, ?_⟩
        rw [Fin.lt_def] at hlt ⊢
        rw [hval1] at hlt
        omega
      · rintro (rfl | ⟨hτ0, hlt⟩)
        · exact absurd rfl hτα
        · refine ⟨hτ0, ?_⟩
          rw [Fin.lt_def] at hlt ⊢
          rw [hval1]
          have hne_v : (α.1 τ).val - 1 ≠ τ.val := fun hv => hne_step (Fin.ext (by rw [hval1]; exact hv))
          omega
  rw [hdrops_eq, Finset.card_insert_of_notMem (fun h => hα0_not_S₂ (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem h0S₂, hS₂_val]
  omega

/-! ### Part 3: Full cycles, pos, cyc3, blockSwap -/

private lemma fullCycle_finRotate (N : ℕ) (hN : 2 ≤ N) : FullCycle (finRotate N) := by
  obtain ⟨m, rfl⟩ := exists_add_of_le hN
  rw [add_comm]
  refine ⟨isCycle_finRotate, fun x => ?_⟩
  have : NeZero (m + 2) := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have := congrArg (· - x) h
  simp at this

private lemma fullCycle_conj {N : ℕ} (hN : 2 ≤ N) {r p : Perm (Fin N)}
    (hr : p * r * p⁻¹ = finRotate N) : FullCycle r := by
  have hfc := fullCycle_finRotate N hN
  have hreq : r = p⁻¹ * finRotate N * p := by rw [← hr]; group
  rw [hreq]
  refine ⟨hfc.1.conj, fun x => ?_⟩
  intro hx
  apply hfc.2 (p x)
  have := congrArg p hx
  simpa [Perm.mul_apply] using this

private lemma fullCycle_orderOf {N : ℕ} {r : Perm (Fin N)} (hr : FullCycle r) :
    orderOf r = N := by
  rw [hr.1.orderOf]
  have hsup : r.support = Finset.univ := by ext x; simp [Perm.mem_support, hr.2 x]
  rw [hsup, Finset.card_univ, Fintype.card_fin]

private lemma fullCycle_pow_inj {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r) :
    Function.Injective (fun k : Fin N => (r ^ k.val) 0) := by
  have hsup : r.support = Finset.univ := by ext x; simp [Perm.mem_support, hr.2 x]
  have hcyc : r.IsCycleOn (r.support : Set (Fin N)) := by
    have hc := hr.1.isCycleOn
    convert hc using 1
    ext x; simp [Perm.mem_support]
  have h0 : (0 : Fin N) ∈ r.support := by rw [hsup]; exact Finset.mem_univ 0
  intro a b hab
  have hmod := (hcyc.pow_apply_eq_pow_apply h0).mp hab
  rw [hsup, Finset.card_univ, Fintype.card_fin] at hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  exact Fin.ext hmod

private noncomputable def pos {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r) :
    Perm (Fin N) :=
  (Equiv.ofBijective (fun k : Fin N => (r ^ k.val) 0)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fullCycle_pow_inj hr, rfl⟩)).symm

private lemma pos_symm_apply {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r) (k : Fin N) :
    (pos hr).symm k = (r ^ k.val) 0 := rfl

private lemma pos_zero {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r) :
    pos hr 0 = 0 := by
  rw [← Equiv.eq_symm_apply, pos_symm_apply]
  simp

private lemma pos_conj {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r) :
    pos hr * r * (pos hr)⁻¹ = finRotate N := by
  ext k
  rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_def, pos_symm_apply]
  have h1 : r ((r ^ k.val) 0) = (r ^ (k.val + 1)) 0 := by
    rw [pow_succ', Perm.mul_apply]
  rw [h1]
  have hmod : (r ^ (k.val + 1)) 0 = (r ^ (k + 1).val) 0 := by
    have hkval : (k + 1).val = (k.val + 1) % N := by simp [Fin.val_add]
    rw [hkval]
    by_cases hlast : k.val + 1 = N
    · rw [hlast, Nat.mod_self, pow_zero]
      have hpow_ord : (r ^ orderOf r) 0 = 0 := by rw [pow_orderOf_eq_one, Perm.one_apply]
      have hord : (r ^ N) 0 = 0 := by rwa [fullCycle_orderOf hr] at hpow_ord
      rw [hord, Perm.one_apply]
    · have hlt : k.val + 1 < N := lt_of_le_of_ne k.isLt hlast
      rw [Nat.mod_eq_of_lt hlt]
  rw [hmod, ← pos_symm_apply hr (k + 1), Equiv.apply_symm_apply, finRotate_apply]

private lemma pos_apply_r {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r) (x : Fin N) :
    pos hr (r x) = pos hr x + 1 := by
  have h := congrArg (fun f : Perm (Fin N) => f (pos hr x)) (pos_conj hr)
  simpa [Perm.mul_apply, finRotate_apply] using h

private lemma pos_finRotate {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    pos (fullCycle_finRotate N hN) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  apply Perm.ext
  intro x
  rw [Perm.one_apply, ← Equiv.eq_symm_apply, pos_symm_apply]
  induction x using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ', Perm.mul_apply, ← ih, finRotate_apply]
    ext
    have h1 : (1 : Fin m.succ).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]

private lemma pos_conj_perm {N : ℕ} [NeZero N] {r p : Perm (Fin N)}
    (hr : FullCycle r) (hp : FullCycle (p * r * p⁻¹)) (hp0 : p 0 = 0) :
    pos hp = pos hr * p⁻¹ := by
  apply Equiv.symm_bijective.injective
  apply Perm.ext
  intro k
  have hinv : (pos hr * p⁻¹)⁻¹ = p * (pos hr)⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
  change ((pos hp)⁻¹) k = ((pos hr * p⁻¹)⁻¹) k
  rw [hinv, Perm.mul_apply,
    show (pos hp)⁻¹ k = (pos hp).symm k from rfl,
    show (pos hr)⁻¹ k = (pos hr).symm k from rfl,
    pos_symm_apply, pos_symm_apply]
  have hpow : ∀ m : ℕ, ((p * r * p⁻¹) ^ m) 0 = p ((r ^ m) 0) := by
    intro m
    have hconj : (p * r * p⁻¹) ^ m = p * r ^ m * p⁻¹ := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', pow_succ', ih]; group
    rw [hconj, Perm.mul_apply, Perm.mul_apply, Perm.inv_def,
      show p.symm 0 = 0 from p.symm_apply_eq.mpr hp0.symm]
  exact hpow k.val

def cyc3 {N : ℕ} (a b c : Fin N) : Perm (Fin N) :=
  Equiv.swap a b * Equiv.swap b c

private lemma cyc3_apply_a {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    cyc3 a b c a = b := by
  simp [cyc3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]

private lemma cyc3_apply_b {N : ℕ} {a b c : Fin N} (hbc : b ≠ c) (hac : a ≠ c) :
    cyc3 a b c b = c := by
  simp [cyc3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma cyc3_apply_c {N : ℕ} {a b c : Fin N} :
    cyc3 a b c c = a := by
  simp [cyc3, Perm.mul_apply]

private lemma cyc3_apply_other {N : ℕ} {a b c x : Fin N}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : cyc3 a b c x = x := by
  simp [cyc3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma cyc3_inv {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (cyc3 a b c)⁻¹ = cyc3 a c b := by
  apply inv_eq_of_mul_eq_one_right
  ext x
  rw [Perm.mul_apply, Perm.one_apply]
  by_cases hxa : x = a
  · subst hxa; rw [cyc3_apply_a hac hab, cyc3_apply_c]
  · by_cases hxb : x = b
    · subst hxb; rw [cyc3_apply_c, cyc3_apply_a hab hac]
    · by_cases hxc : x = c
      · subst hxc; rw [cyc3_apply_b hbc.symm hab, cyc3_apply_b hbc hac]
      · rw [cyc3_apply_other hxa hxc hxb, cyc3_apply_other hxa hxb hxc]

private lemma fin_add_one_val_of_lt {N : ℕ} [NeZero N] {x : Fin N} (h2 : 2 ≤ N)
    (hx : x.val + 1 < N) : (x + 1).val = x.val + 1 := by
  have h1 : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hx]

private lemma fin_add_one_eq_zero {N : ℕ} [NeZero N] (h2 : 2 ≤ N) {x : Fin N} (hx : x.val + 1 = N) :
    x + 1 = 0 := by
  ext
  have h1 : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Fin.val_zero, hx, Nat.mod_self]

private def blockSwapFun {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) : Fin N :=
  if h1 : p.val ≤ pa then p
  else if h2 : p.val ≤ pb then ⟨p.val + (pc - pb), by rcases h with ⟨_, _, _⟩; omega⟩
  else if h3 : p.val ≤ pc then ⟨p.val - (pb - pa), by rcases h with ⟨_, _, _⟩; omega⟩
  else p

private def blockSwapInv {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) : Fin N :=
  if h1 : p.val ≤ pa then p
  else if h2 : p.val ≤ pa + (pc - pb) then ⟨p.val + (pb - pa), by rcases h with ⟨_, _, _⟩; omega⟩
  else if h3 : p.val ≤ pc then ⟨p.val - (pc - pb), by rcases h with ⟨_, _, _⟩; omega⟩
  else p

private lemma blockSwapFun_val {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) :
    (blockSwapFun pa pb pc h p).val =
      if p.val ≤ pa then p.val
      else if p.val ≤ pb then p.val + (pc - pb)
      else if p.val ≤ pc then p.val - (pb - pa)
      else p.val := by
  dsimp only [blockSwapFun]; split_ifs <;> rfl

private lemma blockSwapInv_val {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) :
    (blockSwapInv pa pb pc h p).val =
      if p.val ≤ pa then p.val
      else if p.val ≤ pa + (pc - pb) then p.val + (pb - pa)
      else if p.val ≤ pc then p.val - (pc - pb)
      else p.val := by
  dsimp only [blockSwapInv]; split_ifs <;> rfl

def blockSwap {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) : Perm (Fin N) where
  toFun := blockSwapFun pa pb pc h
  invFun := blockSwapInv pa pb pc h
  left_inv p := by
    rcases h with ⟨h1, h2, h3⟩
    ext
    rw [blockSwapInv_val, blockSwapFun_val]
    split_ifs <;> omega
  right_inv p := by
    rcases h with ⟨h1, h2, h3⟩
    ext
    rw [blockSwapFun_val, blockSwapInv_val]
    split_ifs <;> omega

private lemma blockSwap_val {N : ℕ} (pa pb pc : ℕ) (h : pa < pb ∧ pb < pc ∧ pc < N) (p : Fin N) :
    (blockSwap pa pb pc h p).val =
      if p.val ≤ pa then p.val
      else if p.val ≤ pb then p.val + (pc - pb)
      else if p.val ≤ pc then p.val - (pb - pa)
      else p.val :=
  blockSwapFun_val pa pb pc h p

private lemma blockSwap_conj {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : Perm (Fin N)} (hr : FullCycle r)
    {a b c : Fin N} (hab : pos hr a < pos hr b) (hbc : pos hr b < pos hr c) :
    let pa := (pos hr a).val
    let pb := (pos hr b).val
    let pc := (pos hr c).val
    let h : pa < pb ∧ pb < pc ∧ pc < N := ⟨hab, hbc, (pos hr c).isLt⟩
    (blockSwap pa pb pc h * pos hr) * (r * cyc3 a b c) * (blockSwap pa pb pc h * pos hr)⁻¹ =
      finRotate N := by
  intro pa pb pc h
  have hpa : (pos hr a).val = pa := rfl
  have hpb : (pos hr b).val = pb := rfl
  have hpc : (pos hr c).val = pc := rfl
  rcases h with ⟨hpab, hpbc, hpcN⟩
  set h : pa < pb ∧ pb < pc ∧ pc < N := ⟨hpab, hpbc, hpcN⟩
  have hane : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  have hbne : b ≠ c := fun e => by subst e; exact lt_irrefl _ hbc
  have hane' : a ≠ c := fun e => by subst e; exact lt_irrefl _ (lt_trans hab hbc)
  set f := blockSwap pa pb pc h
  set q := f * pos hr
  apply Perm.ext
  intro k
  obtain ⟨x, rfl⟩ : ∃ x : Fin N, q x = k := ⟨q⁻¹ k, by simp⟩
  rw [Perm.mul_apply, Perm.mul_apply]
  have hqq : q⁻¹ (q x) = x := by simp
  rw [hqq, finRotate_apply]
  change f (pos hr (r (cyc3 a b c x))) = f (pos hr x) + 1
  by_cases hxa : x = a
  · subst hxa
    rw [cyc3_apply_a hane hane', pos_apply_r hr]
    have hpb1 : (pos hr b + 1).val = pb + 1 := fin_add_one_val_of_lt hN (by omega)
    ext
    have hf1 : (f (pos hr b + 1)).val = pa + 1 := by
      dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
    have hf2 : (f (pos hr x)).val = pa := by
      dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
    rw [hf1, fin_add_one_val_of_lt hN (by omega), hf2]
  · by_cases hxb : x = b
    · subst hxb
      rw [cyc3_apply_b hbne hane', pos_apply_r hr]
      have hf2 : (f (pos hr x)).val = pc := by
        dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
      by_cases hpc1 : pc + 1 = N
      · have hadd0 : pos hr c + 1 = 0 := fin_add_one_eq_zero hN (by omega)
        have hf1 : (f (pos hr c + 1)).val = 0 := by
          rw [hadd0]; dsimp only [f]; rw [blockSwap_val, Fin.val_zero]; split_ifs <;> omega
        have hf2_last : (f (pos hr x)).val + 1 = N := by omega
        ext; rw [hf1, fin_add_one_eq_zero hN hf2_last, Fin.val_zero]
      · have hval1 : (pos hr c + 1).val = pc + 1 := fin_add_one_val_of_lt hN (by omega)
        have hf1 : (f (pos hr c + 1)).val = pc + 1 := by
          dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
        ext; rw [hf1, fin_add_one_val_of_lt hN (by omega), hf2]
    · by_cases hxc : x = c
      · subst hxc
        rw [cyc3_apply_c, pos_apply_r hr]
        have hval1 : (pos hr a + 1).val = pa + 1 := fin_add_one_val_of_lt hN (by omega)
        have hf1 : (f (pos hr a + 1)).val = pa + 1 + (pc - pb) := by
          dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
        have hf2 : (f (pos hr x)).val = pa + (pc - pb) := by
          dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
        ext; rw [hf1, fin_add_one_val_of_lt hN (by omega), hf2]; omega
      · rw [cyc3_apply_other hxa hxb hxc, pos_apply_r hr]
        have hne_pa : (pos hr x).val ≠ pa := fun he => hxa ((pos hr).injective (Fin.ext he))
        have hne_pb : (pos hr x).val ≠ pb := fun he => hxb ((pos hr).injective (Fin.ext he))
        have hne_pc : (pos hr x).val ≠ pc := fun he => hxc ((pos hr).injective (Fin.ext he))
        by_cases hlast : (pos hr x).val + 1 = N
        · have hadd0 : pos hr x + 1 = 0 := fin_add_one_eq_zero hN hlast
          have hf1 : (f (pos hr x + 1)).val = 0 := by
            rw [hadd0]; dsimp only [f]; rw [blockSwap_val, Fin.val_zero]; split_ifs <;> omega
          have hf2_last : (f (pos hr x)).val + 1 = N := by
            dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
          ext; rw [hf1, fin_add_one_eq_zero hN hf2_last, Fin.val_zero]
        · have hltN : (pos hr x).val + 1 < N := by omega
          have hval1 : (pos hr x + 1).val = (pos hr x).val + 1 := fin_add_one_val_of_lt hN hltN
          have hf1 : (f (pos hr x + 1)).val = (f (pos hr x)).val + 1 := by
            dsimp only [f]; rw [blockSwap_val, blockSwap_val]; split_ifs <;> omega
          have hflt : (f (pos hr x)).val + 1 < N := by
            have := (f (pos hr x + 1)).isLt; omega
          ext; rw [hf1, fin_add_one_val_of_lt hN hflt]

/-! ### Part 4A: Orbits, cycle distances, splitting and merging -/

private lemma pos_congr {N : ℕ} [NeZero N] {r₁ r₂ : Perm (Fin N)} (hr₁ : FullCycle r₁)
    (hr₂ : FullCycle r₂) (h : r₁ = r₂) : pos hr₁ = pos hr₂ := by
  subst h; rfl

private lemma pos_eq_of_conj_eq_finRotate {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r q : Perm (Fin N)} (hr : FullCycle r) (hq : q * r * q⁻¹ = finRotate N)
    (hq0 : q 0 = 0) : pos hr = q := by
  have hp : FullCycle (q * r * q⁻¹) := by rw [hq]; exact fullCycle_finRotate N hN
  have h1 : pos hp = pos hr * q⁻¹ := pos_conj_perm hr hp hq0
  have h2 : pos hp = 1 := by
    rw [pos_congr hp (fullCycle_finRotate N hN) hq, pos_finRotate hN]
  rw [h2] at h1
  calc pos hr = (pos hr * q⁻¹) * q := by group
    _ = 1 * q := by rw [← h1]
    _ = q := one_mul q

private lemma blockSwap_pos_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : Perm (Fin N)}
    (hr : FullCycle r) {a b c : Fin N} (hab : pos hr a < pos hr b) (hbc : pos hr b < pos hr c) :
    let pa := (pos hr a).val
    let pb := (pos hr b).val
    let pc := (pos hr c).val
    let h : pa < pb ∧ pb < pc ∧ pc < N := ⟨hab, hbc, (pos hr c).isLt⟩
    ∃ hr' : FullCycle (r * cyc3 a b c),
      pos hr' = blockSwap pa pb pc h * pos hr := by
  intro pa pb pc h
  set f := blockSwap pa pb pc h
  set q := f * pos hr
  have hconj : q * (r * cyc3 a b c) * q⁻¹ = finRotate N :=
    blockSwap_conj hN hr hab hbc
  have hr' : FullCycle (r * cyc3 a b c) := fullCycle_conj hN hconj
  have hq0 : q 0 = 0 := by
    rw [Perm.mul_apply, pos_zero]
    ext
    dsimp only [f]
    rw [blockSwap_val, Fin.val_zero]
    split_ifs <;> omega
  exact ⟨hr', pos_eq_of_conj_eq_finRotate hN hr' hconj hq0⟩

section ClassicalOrbits
open Classical

def orbitSet {N : ℕ} (s : Perm (Fin N)) (x : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (s.SameCycle x)

private lemma mem_orbitSet {N : ℕ} {s : Perm (Fin N)} {x y : Fin N} :
    y ∈ orbitSet s x ↔ s.SameCycle x y := by
  simp [orbitSet]

private lemma orbitSet_self {N : ℕ} (s : Perm (Fin N)) (x : Fin N) :
    x ∈ orbitSet s x :=
  mem_orbitSet.mpr (Perm.SameCycle.refl s x)

private lemma orbitSet_eq_iff {N : ℕ} {s : Perm (Fin N)} {x y : Fin N} :
    orbitSet s x = orbitSet s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have hx : x ∈ orbitSet s y := by rw [← h]; exact orbitSet_self s x
    exact (mem_orbitSet.mp hx).symm
  · intro h
    ext z
    simp only [mem_orbitSet]
    exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

noncomputable def orbitMins {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (s : Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun x => ∀ y, s.SameCycle x y → pos hr x ≤ pos hr y)

noncomputable def orbitMin {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (s : Perm (Fin N)) (x : Fin N) : Fin N :=
  (pos hr).symm (((orbitSet s x).image (pos hr)).min'
    (Finset.Nonempty.image ⟨x, orbitSet_self s x⟩ (pos hr)))

private lemma orbitMin_mem_orbitSet {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (s : Perm (Fin N)) (x : Fin N) : orbitMin hr s x ∈ orbitSet s x := by
  have hmem := Finset.min'_mem ((orbitSet s x).image (pos hr))
    (Finset.Nonempty.image ⟨x, orbitSet_self s x⟩ (pos hr))
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
  have heq : orbitMin hr s x = y := by
    apply (pos hr).injective
    dsimp only [orbitMin]
    rw [Equiv.apply_symm_apply, hy_eq]
  rwa [heq]

private lemma orbitMin_sameCycle {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (s : Perm (Fin N)) (x : Fin N) : s.SameCycle x (orbitMin hr s x) :=
  mem_orbitSet.mp (orbitMin_mem_orbitSet hr s x)

private lemma pos_orbitMin_le {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {s : Perm (Fin N)} {x y : Fin N} (h : s.SameCycle x y) :
    pos hr (orbitMin hr s x) ≤ pos hr y := by
  dsimp only [orbitMin]
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_orbitSet.mpr h))

private lemma orbitMin_mem_orbitMins {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (s : Perm (Fin N)) (x : Fin N) : orbitMin hr s x ∈ orbitMins hr s := by
  simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y hy
  exact pos_orbitMin_le hr ((orbitMin_sameCycle hr s x).trans hy)

private lemma orbitMin_eq_of_mem_orbitMins {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {s : Perm (Fin N)} {x m : Fin N} (hm : m ∈ orbitMins hr s) (hxm : s.SameCycle x m) :
    orbitMin hr s x = m := by
  simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  apply (pos hr).injective
  exact le_antisymm (pos_orbitMin_le hr hxm)
    (hm (orbitMin hr s x) (hxm.symm.trans (orbitMin_sameCycle hr s x)))

private lemma mem_orbitMins_iff {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {s : Perm (Fin N)} {m : Fin N} : m ∈ orbitMins hr s ↔ orbitMin hr s m = m :=
  ⟨fun hm => orbitMin_eq_of_mem_orbitMins hr hm (Perm.SameCycle.refl s m),
   fun h => by rw [← h]; exact orbitMin_mem_orbitMins hr s m⟩

private lemma orbitMin_eq_iff {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {s : Perm (Fin N)} {x y : Fin N} : orbitMin hr s x = orbitMin hr s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have h1 := orbitMin_sameCycle hr s x
    have h2 := orbitMin_sameCycle hr s y
    rw [h] at h1
    exact h1.trans h2.symm
  · intro h
    exact orbitMin_eq_of_mem_orbitMins hr (orbitMin_mem_orbitMins hr s y)
      (h.trans (orbitMin_sameCycle hr s y))

private lemma orbitMin_conj {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : FullCycle r)
    (hp : FullCycle (p * r * p⁻¹)) (hp0 : p 0 = 0) (s : Perm (Fin N)) (x : Fin N) :
    orbitMin hp (p * s * p⁻¹) (p x) = p (orbitMin hr s x) := by
  have hpos : ∀ z, pos hp (p z) = pos hr z := fun z => by
    rw [pos_conj_perm hr hp hp0, Perm.mul_apply]; simp
  have hm : p (orbitMin hr s x) ∈ orbitMins hp (p * s * p⁻¹) := by
    simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    obtain ⟨w, rfl⟩ : ∃ w, p w = y := ⟨p⁻¹ y, by simp⟩
    have hsw : s.SameCycle (orbitMin hr s x) w := by
      have := Perm.sameCycle_conj.mp hy
      simpa using this
    rw [hpos, hpos]
    exact pos_orbitMin_le hr ((orbitMin_sameCycle hr s x).trans hsw)
  exact orbitMin_eq_of_mem_orbitMins hp hm ((orbitMin_sameCycle hr s x).conj)

private lemma orbitMins_conj {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : FullCycle r)
    (hp : FullCycle (p * r * p⁻¹)) (hp0 : p 0 = 0) (s : Perm (Fin N)) :
    orbitMins hp (p * s * p⁻¹) = (orbitMins hr s).image p := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
    refine Finset.mem_image.mpr ⟨orbitMin hr s x, orbitMin_mem_orbitMins hr s x, ?_⟩
    rw [← orbitMin_conj hr hp hp0 s x, orbitMin_eq_of_mem_orbitMins hp hy (Perm.SameCycle.refl _ _)]
  · intro hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_orbitMins_iff] at hm ⊢
    rw [orbitMin_conj hr hp hp0 s m, hm]

private lemma orbitCount_eq_card_orbitMins {N : ℕ} [NeZero N] {r : Perm (Fin N)}
    (hr : FullCycle r) (s : Perm (Fin N)) :
    orbitCount s = (orbitMins hr s).card := by
  set O : Finset (Finset (Fin N)) := Finset.univ.image (orbitSet s)
  have hO_mins : O.card = (orbitMins hr s).card := by
    symm
    refine Finset.card_bij (fun m _ => orbitSet s m) ?_ ?_ ?_
    · intro m _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    · intro m₁ hm₁ m₂ hm₂ h
      rw [orbitSet_eq_iff] at h
      rw [← orbitMin_eq_of_mem_orbitMins hr hm₁ (Perm.SameCycle.refl s m₁),
        orbitMin_eq_of_mem_orbitMins hr hm₂ h]
    · intro S hS
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨orbitMin hr s x, orbitMin_mem_orbitMins hr s x,
        orbitSet_eq_iff.mpr (orbitMin_sameCycle hr s x).symm⟩
  set A : Finset (Finset (Fin N)) := (Finset.univ \ s.support).image (fun x => ({x} : Finset (Fin N)))
  set B : Finset (Finset (Fin N)) := s.cycleFactorsFinset.image Perm.support
  have hO_eq : O = A ∪ B := by
    ext S
    simp only [O, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Perm.mem_support, ne_eq]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : s x = x
      · left
        refine ⟨x, fun hne => hne hx, ?_⟩
        ext y
        simp only [Finset.mem_singleton, mem_orbitSet]
        exact ⟨fun hy => by rw [hy], fun h => (h.eq_of_left hx).symm⟩
      · right
        refine ⟨s.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hx), ?_⟩
        ext y
        rw [Perm.mem_support_cycleOf_iff' hx, mem_orbitSet]
    · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
      · refine ⟨x, ?_⟩
        ext y
        simp only [Finset.mem_singleton, mem_orbitSet]
        exact ⟨fun h => (h.eq_of_left (not_not.mp hx)).symm, fun hy => by rw [hy]⟩
      · have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).left
        obtain ⟨a, ha⟩ := hcyc.nonempty_support
        have hc_eq : c = s.cycleOf a := Perm.cycle_is_cycleOf ha hc
        have hsa : s a ≠ a := by
          have : a ∈ s.support := Perm.support_cycleOf_le s a (hc_eq ▸ ha)
          exact Perm.mem_support.mp this
        refine ⟨a, ?_⟩
        ext y
        rw [mem_orbitSet, hc_eq, Perm.mem_support_cycleOf_iff' hsa]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hSA
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hSB
    have h2 : 2 ≤ c.support.card := (Perm.mem_cycleFactorsFinset_iff.mp hc).left.two_le_card_support
    rw [hce, Finset.card_singleton] at h2
    omega
  have hA : A.card = (Finset.univ \ s.support).card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hB : B.card = s.cycleFactorsFinset.card := by
    refine Finset.card_image_of_injOn ?_
    intro c₁ hc₁ c₂ hc₂ hsup
    obtain ⟨a, ha₁⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc₁).left.nonempty_support
    have ha₂ : a ∈ c₂.support := hsup ▸ ha₁
    rw [Perm.cycle_is_cycleOf ha₁ hc₁, Perm.cycle_is_cycleOf ha₂ hc₂]
  rw [← hO_mins, hO_eq, Finset.card_union_of_disjoint hdisj, hA, hB]
  rfl

private lemma exists_pos_pow_eq_self {N : ℕ} (s : Perm (Fin N)) (u : Fin N) :
    ∃ k : ℕ, 0 < k ∧ (s ^ k) u = u := by
  obtain ⟨k, hk, _, hku⟩ := (Perm.SameCycle.refl s u).exists_pow_eq
  exact ⟨k, hk, hku⟩

noncomputable def cycleLen {N : ℕ} (s : Perm (Fin N)) (u : Fin N) : ℕ :=
  Nat.find (exists_pos_pow_eq_self s u)

private lemma cycleLen_pos {N : ℕ} (s : Perm (Fin N)) (u : Fin N) : 0 < cycleLen s u :=
  (Nat.find_spec (exists_pos_pow_eq_self s u)).1

private lemma pow_cycleLen {N : ℕ} (s : Perm (Fin N)) (u : Fin N) :
    (s ^ cycleLen s u) u = u :=
  (Nat.find_spec (exists_pos_pow_eq_self s u)).2

private lemma cycleLen_le {N : ℕ} {s : Perm (Fin N)} {u : Fin N} {k : ℕ}
    (hk : 0 < k) (hku : (s ^ k) u = u) : cycleLen s u ≤ k :=
  Nat.find_le ⟨hk, hku⟩

private lemma pow_mul_cycleLen {N : ℕ} (s : Perm (Fin N)) (u : Fin N) (q r : ℕ) :
    (s ^ (q * cycleLen s u + r)) u = (s ^ r) u := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_assoc, add_comm (cycleLen s u) r, ← add_assoc, pow_add,
      Perm.mul_apply, pow_cycleLen, ih]

private lemma sameCycle_iff_exists_pow_lt {N : ℕ} (s : Perm (Fin N)) (u y : Fin N) :
    s.SameCycle u y ↔ ∃ k : ℕ, k < cycleLen s u ∧ (s ^ k) u = y := by
  constructor
  · intro h
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    refine ⟨m % cycleLen s u, Nat.mod_lt _ (cycleLen_pos s u), ?_⟩
    have hdiv := Nat.div_add_mod m (cycleLen s u)
    rw [mul_comm] at hdiv
    conv_rhs => rw [← hm, ← hdiv, pow_mul_cycleLen]
  · rintro ⟨k, _, rfl⟩
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s u)

private lemma pow_eq_pow_of_lt_cycleLen {N : ℕ} {s : Perm (Fin N)} {u : Fin N}
    {k₁ k₂ : ℕ} (hk₁ : k₁ < cycleLen s u) (hk₂ : k₂ < cycleLen s u)
    (heq : (s ^ k₁) u = (s ^ k₂) u) : k₁ = k₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ heq.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have hdiff : (s ^ (k₂ - k₁)) u = u := by
      apply (s ^ k₁).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
      exact heq.symm
    have hle_ord := cycleLen_le (Nat.sub_pos_of_lt hlt) hdiff
    omega

noncomputable def stepDist {N : ℕ} (s : Perm (Fin N)) (u y : Fin N) : ℕ :=
  if h : s.SameCycle u y then Nat.find ((sameCycle_iff_exists_pow_lt s u y).mp h) else 0

private lemma stepDist_lt {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} (h : s.SameCycle u y) :
    stepDist s u y < cycleLen s u := by
  dsimp only [stepDist]
  rw [dif_pos h]
  exact (Nat.find_spec ((sameCycle_iff_exists_pow_lt s u y).mp h)).1

private lemma pow_stepDist {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} (h : s.SameCycle u y) :
    (s ^ stepDist s u y) u = y := by
  dsimp only [stepDist]
  rw [dif_pos h]
  exact (Nat.find_spec ((sameCycle_iff_exists_pow_lt s u y).mp h)).2

private lemma stepDist_eq_of_lt {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} {k : ℕ}
    (hk : k < cycleLen s u) (hpow : (s ^ k) u = y) : stepDist s u y = k := by
  have h : s.SameCycle u y := (sameCycle_iff_exists_pow_lt s u y).mpr ⟨k, hk, hpow⟩
  exact pow_eq_pow_of_lt_cycleLen (stepDist_lt h) hk (by rw [pow_stepDist h, hpow])

private lemma stepDist_self {N : ℕ} (s : Perm (Fin N)) (u : Fin N) :
    stepDist s u u = 0 :=
  stepDist_eq_of_lt (cycleLen_pos s u) rfl

private lemma stepDist_pos_iff {N : ℕ} {s : Perm (Fin N)} {u y : Fin N} (h : s.SameCycle u y) :
    0 < stepDist s u y ↔ y ≠ u := by
  constructor
  · intro hp he
    subst he
    rw [stepDist_self] at hp
    omega
  · intro hne
    by_contra hz
    have h0 : stepDist s u y = 0 := by omega
    have := pow_stepDist h
    rw [h0, pow_zero, Perm.one_apply] at this
    exact hne this.symm

private lemma cycleLen_congr {N : ℕ} {s : Perm (Fin N)} {u v : Fin N} (h : s.SameCycle u v) :
    cycleLen s v = cycleLen s u := by
  have h1 : (s ^ cycleLen s u) v = v := by
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    rw [← hm, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, pow_cycleLen]
  have h2 : (s ^ cycleLen s v) u = u := by
    obtain ⟨m, _, _, hm⟩ := h.symm.exists_pow_eq
    rw [← hm, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, pow_cycleLen]
  exact le_antisymm (cycleLen_le (cycleLen_pos s u) h1) (cycleLen_le (cycleLen_pos s v) h2)

noncomputable def betweenCycle {N : ℕ} (s : Perm (Fin N)) (u v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun y => s.SameCycle u y ∧ 0 < stepDist s u y ∧ stepDist s u y < stepDist s u v)

private lemma mem_betweenCycle {N : ℕ} {s : Perm (Fin N)} {u v y : Fin N} :
    y ∈ betweenCycle s u v ↔ s.SameCycle u y ∧ 0 < stepDist s u y ∧ stepDist s u y < stepDist s u v := by
  simp [betweenCycle]

private lemma stepDist_sub {N : ℕ} {s : Perm (Fin N)} {u a y : Fin N}
    (ha : s.SameCycle u a) (hy : s.SameCycle u y) (hle : stepDist s u a ≤ stepDist s u y) :
    stepDist s a y = stepDist s u y - stepDist s u a := by
  have hlt : stepDist s u y - stepDist s u a < cycleLen s a := by
    rw [cycleLen_congr ha]
    have := stepDist_lt hy
    omega
  apply stepDist_eq_of_lt hlt
  have hsum := congrArg (s ^ (stepDist s u y - stepDist s u a)) (pow_stepDist ha)
  rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, pow_stepDist hy] at hsum
  exact hsum.symm

private lemma orbitSet_eq_image_of_loop {N : ℕ} (s' : Perm (Fin N)) (a : Fin N) (L : ℕ) (hL : 0 < L)
    (f : ℕ → Fin N) (hf0 : f 0 = a)
    (hstep : ∀ k < L, s' (f k) = if k + 1 < L then f (k + 1) else a) :
    (∀ k < L, (s' ^ k) a = f k) ∧ (s' ^ L) a = a ∧ orbitSet s' a = (Finset.range L).image f := by
  have hpow : ∀ k < L, (s' ^ k) a = f k := by
    intro k hk
    induction k with
    | zero => simpa using hf0.symm
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), hstep k (by omega)]
      simp [hk]
  have hLpow : (s' ^ L) a = a := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
    subst hm
    rw [pow_succ', Perm.mul_apply, hpow m (Nat.lt_succ_self m), hstep m (Nat.lt_succ_self m)]
    simp
  have hmul : ∀ q r : ℕ, (s' ^ (q * L + r)) a = (s' ^ r) a := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_assoc, add_comm L r, ← add_assoc, pow_add, Perm.mul_apply, hLpow, ih]
  refine ⟨hpow, hLpow, ?_⟩
  ext y
  simp only [mem_orbitSet, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hy
    obtain ⟨m, _, _, hm⟩ := hy.exists_pow_eq
    refine ⟨m % L, Nat.mod_lt _ hL, ?_⟩
    have hdiv := Nat.div_add_mod m L
    rw [mul_comm] at hdiv
    rw [← hpow (m % L) (Nat.mod_lt _ hL), ← hmul (m / L) (m % L), hdiv, hm]
  · rintro ⟨k, hk, rfl⟩
    rw [← hpow k hk]
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s' a)

private lemma orbitSet_eq_image_inj {N : ℕ} {s' : Perm (Fin N)} {a : Fin N} {L : ℕ} (hL : 0 < L)
    {f : ℕ → Fin N} (hf0 : f 0 = a)
    (hstep : ∀ k < L, s' (f k) = if k + 1 < L then f (k + 1) else a)
    (hinj : ∀ j k, j < L → k < L → f j = f k → j = k) :
    orbitSet s' a = (Finset.range L).image f ∧ cycleLen s' a = L ∧
      ∀ k < L, stepDist s' a (f k) = k := by
  obtain ⟨hpow, hLpow, hset⟩ := orbitSet_eq_image_of_loop s' a L hL f hf0 hstep
  have hlen : cycleLen s' a = L := by
    refine le_antisymm (cycleLen_le hL hLpow) ?_
    by_contra hlt
    have hlt' : cycleLen s' a < L := by omega
    have heq := hpow (cycleLen s' a) hlt'
    have h_eq : f (cycleLen s' a) = f 0 := heq.symm.trans ((pow_cycleLen s' a).trans hf0.symm)
    have := hinj (cycleLen s' a) 0 hlt' hL h_eq
    have := cycleLen_pos s' a
    omega
  refine ⟨hset, hlen, fun k hk => stepDist_eq_of_lt (by rw [hlen]; exact hk) (hpow k hk)⟩

private lemma orbitSet_eq_of_eq_on {N : ℕ} {s s' : Perm (Fin N)} {x : Fin N}
    (heq : ∀ y ∈ orbitSet s x, s' y = s y) :
    orbitSet s' x = orbitSet s x := by
  have hpow : ∀ k : ℕ, (s' ^ k) x = (s ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact heq _ (mem_orbitSet.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s x)))
  ext y
  simp only [mem_orbitSet]
  constructor
  · intro h
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    rw [hpow m] at hm
    rw [← hm]
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s x)
  · intro h
    obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
    rw [← hpow m] at hm
    rw [← hm]
    exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s' x)

private lemma sameCycle_split {N : ℕ} (s : Perm (Fin N)) {c c' τ : Fin N}
    (hcτ : s.SameCycle c τ) (hc' : c' ∈ betweenCycle s c τ) :
    let s' := s * cyc3 c τ c'
    let ord := cycleLen s c
    let d' := stepDist s c c'
    let dτ := stepDist s c τ
    (0 < d' ∧ d' < dτ ∧ dτ < ord) ∧
    (orbitSet s' c = Finset.univ.filter (fun y => s.SameCycle c y ∧
        (stepDist s c y = 0 ∨ dτ < stepDist s c y))) ∧
    (orbitSet s' τ = Finset.univ.filter (fun y => s.SameCycle c y ∧
        (stepDist s c y = dτ ∨ (d' < stepDist s c y ∧ stepDist s c y < dτ)))) ∧
    (orbitSet s' c' = Finset.univ.filter (fun y => s.SameCycle c y ∧
        (stepDist s c y = d' ∨ (0 < stepDist s c y ∧ stepDist s c y < d')))) ∧
    (∀ x, ¬ s.SameCycle c x → orbitSet s' x = orbitSet s x) := by
  intro s' ord d' dτ
  obtain ⟨hc'sc, hd'_pos_raw, hd'_lt_raw⟩ := mem_betweenCycle.mp hc'
  have hd'_pos : 0 < d' := hd'_pos_raw
  have hd'_lt : d' < dτ := hd'_lt_raw
  have hdτ_lt : dτ < ord := stepDist_lt hcτ
  have hne_cc' : c ≠ c' := fun e => by
    have : d' = 0 := by dsimp only [d']; rw [← e, stepDist_self]
    omega
  have hne_c'τ : c' ≠ τ := fun e => by
    have : d' = dτ := by dsimp only [d', dτ]; rw [e]
    omega
  have hne_cτ : c ≠ τ := fun e => by
    have : dτ = 0 := by dsimp only [dτ]; rw [← e, stepDist_self]
    omega
  have hdisj_x : ∀ y, s.SameCycle c y → stepDist s c y ≠ 0 → stepDist s c y ≠ d' →
      stepDist s c y ≠ dτ → y ≠ c ∧ y ≠ τ ∧ y ≠ c' := by
    intro y _ h0 hd1 hd2
    refine ⟨fun e => h0 (e ▸ stepDist_self s c),
      fun e => hd2 (e ▸ rfl),
      fun e => hd1 (e ▸ rfl)⟩
  have hstep_s : ∀ k, k < ord → s ((s ^ k) c) = if k + 1 < ord then (s ^ (k + 1)) c else c := by
    intro k hk
    rw [← Perm.mul_apply, ← pow_succ']
    by_cases h1 : k + 1 < ord
    · rw [if_pos h1]
    · have hkord : k + 1 = ord := by omega
      rw [if_neg h1, hkord, pow_cycleLen]
  -- Cycle 1: containing c
  let f₁ : ℕ → Fin N := fun k => if k = 0 then c else (s ^ (dτ + k)) c
  have hf₁ : orbitSet s' c = (Finset.range (ord - dτ)).image f₁ := by
    refine (orbitSet_eq_image_of_loop s' c (ord - dτ) (by omega) f₁ (by simp [f₁]) ?_).2.2
    intro k hk
    dsimp only [f₁, s', Perm.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, cyc3_apply_a hne_cτ hne_cc']
      have hpowτ : (s ^ dτ) c = τ := pow_stepDist hcτ
      rw [← hpowτ, hstep_s dτ hdτ_lt]
      by_cases h1 : dτ + 1 < ord
      · rw [if_pos h1, if_pos (by omega : 0 + 1 < ord - dτ), if_neg (by omega : (0 + 1 : ℕ) ≠ 0)]
      · have : ¬ (0 + 1 < ord - dτ) := by omega
        rw [if_neg h1, if_neg this]
    · rw [if_neg hk0]
      have hysc : s.SameCycle c ((s ^ (dτ + k)) c) :=
        Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      have hdy : stepDist s c ((s ^ (dτ + k)) c) = dτ + k :=
        stepDist_eq_of_lt (by omega) rfl
      obtain ⟨h1, h2, h3⟩ := hdisj_x _ hysc (by omega) (by omega) (by omega)
      rw [cyc3_apply_other h1 h2 h3, hstep_s (dτ + k) (by omega)]
      by_cases h4 : dτ + k + 1 < ord
      · rw [if_pos h4, if_pos (by omega : k + 1 < ord - dτ), if_neg (by omega : k + 1 ≠ 0), add_assoc]
      · rw [if_neg h4, if_neg (by omega : ¬ (k + 1 < ord - dτ))]
  -- Cycle 2: containing τ
  let f₂ : ℕ → Fin N := fun k => if k = 0 then τ else (s ^ (d' + k)) c
  have hf₂ : orbitSet s' τ = (Finset.range (dτ - d')).image f₂ := by
    refine (orbitSet_eq_image_of_loop s' τ (dτ - d') (by omega) f₂ (by simp [f₂]) ?_).2.2
    intro k hk
    dsimp only [f₂, s', Perm.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, cyc3_apply_b hne_c'τ.symm hne_cc']
      have hpowc' : (s ^ d') c = c' := pow_stepDist hc'sc
      rw [← hpowc', ← Perm.mul_apply, ← pow_succ']
      by_cases h1 : 0 + 1 < dτ - d'
      · rw [if_pos h1, if_neg (by omega : (0 + 1 : ℕ) ≠ 0)]
      · have h1eq : d' + 1 = dτ := by omega
        rw [if_neg h1, h1eq, pow_stepDist hcτ]
    · rw [if_neg hk0]
      have hysc : s.SameCycle c ((s ^ (d' + k)) c) :=
        Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      have hdy : stepDist s c ((s ^ (d' + k)) c) = d' + k :=
        stepDist_eq_of_lt (by omega) rfl
      obtain ⟨h1, h2, h3⟩ := hdisj_x _ hysc (by omega) (by omega) (by omega)
      rw [cyc3_apply_other h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
      by_cases h4 : k + 1 < dτ - d'
      · rw [if_pos h4, if_neg (by omega : k + 1 ≠ 0), add_assoc]
      · have h4eq : d' + k + 1 = dτ := by omega
        rw [if_neg h4, h4eq, pow_stepDist hcτ]
  -- Cycle 3: containing c'
  let f₃ : ℕ → Fin N := fun k => if k = 0 then c' else (s ^ k) c
  have hf₃ : orbitSet s' c' = (Finset.range d').image f₃ := by
    refine (orbitSet_eq_image_of_loop s' c' d' hd'_pos f₃ (by simp [f₃]) ?_).2.2
    intro k hk
    dsimp only [f₃, s', Perm.mul_apply]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, cyc3_apply_c]
      by_cases h1 : 0 + 1 < d'
      · rw [if_pos h1, if_neg (by omega), pow_one]
      · have h1eq : (1 : ℕ) = d' := by omega
        have hsc : (s ^ 1) c = c' := by
          have : (s ^ d') c = c' := pow_stepDist hc'sc
          rwa [← h1eq] at this
        rw [if_neg h1]
        simpa using hsc
    · rw [if_neg hk0]
      have hysc : s.SameCycle c ((s ^ k) c) :=
        Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      have hdy : stepDist s c ((s ^ k) c) = k := stepDist_eq_of_lt (by omega) rfl
      obtain ⟨h1, h2, h3⟩ := hdisj_x _ hysc (by omega) (by omega) (by omega)
      rw [cyc3_apply_other h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
      by_cases h4 : k + 1 < d'
      · rw [if_pos h4, if_neg (by omega : k + 1 ≠ 0)]
      · have h4eq : k + 1 = d' := by omega
        rw [if_neg h4, h4eq, pow_stepDist hc'sc]
  refine ⟨⟨hd'_pos, hd'_lt, hdτ_lt⟩, ?_, ?_, ?_, ?_⟩
  · ext y
    rw [hf₁, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simp [f₁, Perm.SameCycle.refl]
        · simp only [f₁, hk0, ↓reduceIte]
          exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      · by_cases hk0 : k = 0
        · subst hk0; left; simp [f₁, stepDist_self]
        · right
          simp only [f₁, hk0, ↓reduceIte]
          have hdk : stepDist s c ((s ^ (dτ + k)) c) = dτ + k := stepDist_eq_of_lt (by omega) rfl
          rw [hdk]; omega
    · rintro ⟨_, hy, hcases⟩
      rcases hcases with h0 | hgt
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f₁, ↓reduceIte]
        have := pow_stepDist hy
        rwa [h0, pow_zero, Perm.one_apply] at this
      · refine ⟨stepDist s c y - dτ, Finset.mem_range.mpr (by have := stepDist_lt hy; change _ < ord at this; omega), ?_⟩
        have hpos : stepDist s c y - dτ ≠ 0 := by omega
        simp only [f₁, hpos, ↓reduceIte, Nat.add_sub_cancel' (le_of_lt hgt)]
        exact pow_stepDist hy
  · ext y
    rw [hf₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simpa [f₂] using hcτ
        · simp only [f₂, hk0, ↓reduceIte]
          exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      · by_cases hk0 : k = 0
        · subst hk0; left; simp [f₂]; rfl
        · right
          simp only [f₂, hk0, ↓reduceIte]
          have hdk : stepDist s c ((s ^ (d' + k)) c) = d' + k := stepDist_eq_of_lt (by omega) rfl
          rw [hdk]; omega
    · rintro ⟨_, hy, heq | ⟨hlt1, hlt2⟩⟩
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f₂, ↓reduceIte]
        have hτ_eq : (s ^ dτ) c = τ := pow_stepDist hcτ
        rw [← pow_stepDist hy, heq, hτ_eq]
      · refine ⟨stepDist s c y - d', Finset.mem_range.mpr (by omega), ?_⟩
        have hpos : stepDist s c y - d' ≠ 0 := by omega
        simp only [f₂, hpos, ↓reduceIte, Nat.add_sub_cancel' (le_of_lt hlt1)]
        exact pow_stepDist hy
  · ext y
    rw [hf₃, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · subst hk0; simpa [f₃] using hc'sc
        · simp only [f₃, hk0, ↓reduceIte]
          exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c)
      · by_cases hk0 : k = 0
        · subst hk0; left; simp [f₃]; rfl
        · right
          simp only [f₃, hk0, ↓reduceIte]
          have hdk : stepDist s c ((s ^ k) c) = k := stepDist_eq_of_lt (by omega) rfl
          rw [hdk]; omega
    · rintro ⟨_, hy, heq | ⟨hlt1, hlt2⟩⟩
      · refine ⟨0, Finset.mem_range.mpr hd'_pos, ?_⟩
        simp only [f₃, ↓reduceIte]
        have hc'_eq : (s ^ d') c = c' := pow_stepDist hc'sc
        rw [← pow_stepDist hy, heq, hc'_eq]
      · refine ⟨stepDist s c y, Finset.mem_range.mpr hlt2, ?_⟩
        have hpos : stepDist s c y ≠ 0 := by omega
        simp only [f₃, hpos, ↓reduceIte]
        exact pow_stepDist hy
  · intro x hncx
    refine orbitSet_eq_of_eq_on ?_
    intro y hy
    have hncy : ¬ s.SameCycle c y := fun h => hncx (h.trans (mem_orbitSet.mp hy).symm)
    have hya : y ≠ c := fun e => hncy (e ▸ Perm.SameCycle.refl s c)
    have hyb : y ≠ τ := fun e => hncy (e ▸ hcτ)
    have hyc : y ≠ c' := fun e => hncy (e ▸ hc'sc)
    dsimp only [s', Perm.mul_apply]
    rw [cyc3_apply_other hya hyb hyc]

private lemma sameCycle_merge {N : ℕ} (s : Perm (Fin N)) {a b c : Fin N}
    (hab : ¬ s.SameCycle a b) (hbc : ¬ s.SameCycle b c) (hac : ¬ s.SameCycle a c) :
    let s' := s * cyc3 a b c
    orbitSet s' a = orbitSet s a ∪ orbitSet s b ∪ orbitSet s c ∧
    betweenCycle s' a c = orbitSet s b ∪ (orbitSet s c).erase c ∧
    (∀ x, ¬ s.SameCycle a x → ¬ s.SameCycle b x → ¬ s.SameCycle c x → orbitSet s' x = orbitSet s x) := by
  intro s'
  have hne_ab : a ≠ b := fun e => hab (by subst e; exact Perm.SameCycle.refl s a)
  have hne_bc : b ≠ c := fun e => hbc (by subst e; exact Perm.SameCycle.refl s b)
  have hne_ac : a ≠ c := fun e => hac (by subst e; exact Perm.SameCycle.refl s a)
  set oa := cycleLen s a
  set ob := cycleLen s b
  set oc := cycleLen s c
  have hoa : 0 < oa := cycleLen_pos s a
  have hob : 0 < ob := cycleLen_pos s b
  have hoc : 0 < oc := cycleLen_pos s c
  let f : ℕ → Fin N := fun k =>
    if k < ob then (if k = 0 then a else (s ^ k) b)
    else if k < ob + oc then (if k = ob then b else (s ^ (k - ob)) c)
    else if k = ob + oc then c else (s ^ (k - (ob + oc))) a
  have hmem_a : ∀ j, (s ^ j) a ∈ orbitSet s a := fun j =>
    mem_orbitSet.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s a))
  have hmem_b : ∀ j, (s ^ j) b ∈ orbitSet s b := fun j =>
    mem_orbitSet.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s b))
  have hmem_c : ∀ j, (s ^ j) c ∈ orbitSet s c := fun j =>
    mem_orbitSet.mpr (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl s c))
  have hnot_in_b : ∀ j, 0 < j → j < ob →
      (s ^ j) b ≠ a ∧ (s ^ j) b ≠ b ∧ (s ^ j) b ≠ c := by
    intro j hj1 hj2
    have hsb := mem_orbitSet.mp (hmem_b j)
    refine ⟨fun e => hab (by rw [← e]; exact hsb.symm),
      fun e => ?_,
      fun e => hbc (by rw [← e]; exact hsb)⟩
    have := stepDist_eq_of_lt hj2 e
    rw [stepDist_self] at this; omega
  have hnot_in_c : ∀ j, 0 < j → j < oc →
      (s ^ j) c ≠ a ∧ (s ^ j) c ≠ b ∧ (s ^ j) c ≠ c := by
    intro j hj1 hj2
    have hsc := mem_orbitSet.mp (hmem_c j)
    refine ⟨fun e => hac (by rw [← e]; exact hsc.symm),
      fun e => hbc (by rw [← e]; exact hsc.symm),
      fun e => ?_⟩
    have := stepDist_eq_of_lt hj2 e
    rw [stepDist_self] at this; omega
  have hnot_in_a : ∀ j, 0 < j → j < oa →
      (s ^ j) a ≠ a ∧ (s ^ j) a ≠ b ∧ (s ^ j) a ≠ c := by
    intro j hj1 hj2
    have hsa := mem_orbitSet.mp (hmem_a j)
    refine ⟨fun e => ?_,
      fun e => hab (by rw [← e]; exact hsa),
      fun e => hac (by rw [← e]; exact hsa)⟩
    have := stepDist_eq_of_lt hj2 e
    rw [stepDist_self] at this; omega
  have hstep : ∀ k < ob + oc + oa,
      s' (f k) = if k + 1 < ob + oc + oa then f (k + 1) else a := by
    intro k hk
    dsimp only [f, s', Perm.mul_apply]
    by_cases hk1 : k < ob
    · rw [if_pos hk1]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, cyc3_apply_a hne_ab hne_ac]
        have hltL : 0 + 1 < ob + oc + oa := by omega
        rw [if_pos hltL]
        by_cases hob1 : 1 < ob
        · simp [hob1]
        · have heq : ob = 1 := by omega
          simp only [heq, lt_self_iff_false, ↓reduceIte, zero_add,
            show (1 : ℕ) < 1 + oc by omega, ↓reduceIte]
          have : (s ^ 1) b = b := by rw [← heq]; exact pow_cycleLen s b
          simpa using this
      · rw [if_neg hk0]
        obtain ⟨h1, h2, h3⟩ := hnot_in_b k (by omega) hk1
        rw [cyc3_apply_other h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
        have hltL : k + 1 < ob + oc + oa := by omega
        rw [if_pos hltL]
        by_cases hk1' : k + 1 < ob
        · simp [hk1']
        · have hkeq : k + 1 = ob := by omega
          rw [if_neg hk1', if_pos (by omega), if_pos hkeq, hkeq, pow_cycleLen]
    · rw [if_neg hk1]
      by_cases hk2 : k < ob + oc
      · rw [if_pos hk2]
        by_cases hkob : k = ob
        · subst hkob
          rw [if_pos rfl, cyc3_apply_b hne_bc hne_ac]
          have hltL : ob + 1 < ob + oc + oa := by omega
          rw [if_pos hltL, if_neg (by omega)]
          by_cases hoc1 : ob + 1 < ob + oc
          · rw [if_pos hoc1, if_neg (by omega), Nat.add_sub_cancel_left, pow_one]
          · have heq : oc = 1 := by omega
            rw [if_neg (by omega : ¬ (ob + 1 < ob + oc)), if_pos (by omega)]
            have : (s ^ 1) c = c := by rw [← heq]; exact pow_cycleLen s c
            simpa using this
        · rw [if_neg hkob]
          obtain ⟨h1, h2, h3⟩ := hnot_in_c (k - ob) (by omega) (by omega)
          rw [cyc3_apply_other h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
          have hltL : k + 1 < ob + oc + oa := by omega
          rw [if_pos hltL, if_neg (by omega)]
          by_cases hk2' : k + 1 < ob + oc
          · rw [if_pos hk2', if_neg (by omega), show k + 1 - ob = k - ob + 1 by omega]
          · have heq : k - ob + 1 = oc := by omega
            rw [if_neg hk2', if_pos (by omega), heq, pow_cycleLen]
      · rw [if_neg hk2]
        by_cases hkobc : k = ob + oc
        · subst hkobc
          rw [if_pos rfl, cyc3_apply_c]
          by_cases hltL : ob + oc + 1 < ob + oc + oa
          · rw [if_pos hltL, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp [show ob + oc + 1 - (ob + oc) = 1 by omega]
          · have heq : oa = 1 := by omega
            rw [if_neg hltL]
            have : (s ^ 1) a = a := by rw [← heq]; exact pow_cycleLen s a
            simpa using this
        · rw [if_neg hkobc]
          obtain ⟨h1, h2, h3⟩ := hnot_in_a (k - (ob + oc)) (by omega) (by omega)
          rw [cyc3_apply_other h1 h2 h3, ← Perm.mul_apply, ← pow_succ']
          by_cases hltL : k + 1 < ob + oc + oa
          · rw [if_pos hltL, if_neg (by omega), if_neg (by omega), if_neg (by omega),
              show k + 1 - (ob + oc) = k - (ob + oc) + 1 by omega]
          · have heq : k - (ob + oc) + 1 = oa := by omega
            rw [if_neg hltL, heq, pow_cycleLen]
  have hf_mem : ∀ k, f k ∈ (if k < ob then if k = 0 then orbitSet s a else orbitSet s b
      else if k < ob + oc then if k = ob then orbitSet s b else orbitSet s c
      else if k = ob + oc then orbitSet s c else orbitSet s a) := by
    intro k
    dsimp only [f]
    by_cases h1 : k < ob
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : k = 0
      · rw [if_pos h2, if_pos h2]; exact orbitSet_self s a
      · rw [if_neg h2, if_neg h2]; exact hmem_b k
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k < ob + oc
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : k = ob
        · rw [if_pos h3, if_pos h3]; exact orbitSet_self s b
        · rw [if_neg h3, if_neg h3]; exact hmem_c _
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : k = ob + oc
        · rw [if_pos h3, if_pos h3]; exact orbitSet_self s c
        · rw [if_neg h3, if_neg h3]; exact hmem_a _
  have hinj : ∀ j k, j < ob + oc + oa → k < ob + oc + oa → f j = f k → j = k := by
    intro j k hj hk heq
    wlog hle : j ≤ k generalizing j k
    · exact (this k j hk hj heq.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      have hdisj_ab : ∀ x y, x ∈ orbitSet s a → y ∈ orbitSet s b → x ≠ y := fun x y hx hy e =>
        hab ((mem_orbitSet.mp hx).trans (e ▸ (mem_orbitSet.mp hy).symm))
      have hdisj_bc : ∀ x y, x ∈ orbitSet s b → y ∈ orbitSet s c → x ≠ y := fun x y hx hy e =>
        hbc ((mem_orbitSet.mp hx).trans (e ▸ (mem_orbitSet.mp hy).symm))
      have hdisj_ac : ∀ x y, x ∈ orbitSet s a → y ∈ orbitSet s c → x ≠ y := fun x y hx hy e =>
        hac ((mem_orbitSet.mp hx).trans (e ▸ (mem_orbitSet.mp hy).symm))
      by_cases hj1 : j < ob
      · by_cases hk1 : k < ob
        · dsimp only [f] at heq; rw [if_pos hj1, if_pos hk1] at heq
          by_cases hj0 : j = 0
          · subst hj0
            rw [if_pos rfl, if_neg (by omega)] at heq
            exact hdisj_ab a ((s ^ k) b) (orbitSet_self s a) (hmem_b k) heq
          · rw [if_neg hj0, if_neg (by omega)] at heq
            have := pow_eq_pow_of_lt_cycleLen hj1 hk1 heq
            omega
        · by_cases hk2 : k < ob + oc
          · dsimp only [f] at heq; rw [if_pos hj1, if_neg hk1, if_pos hk2] at heq
            by_cases hj0 : j = 0
            · rw [if_pos hj0] at heq
              by_cases hkob : k = ob
              · rw [if_pos hkob] at heq; exact hne_ab heq
              · rw [if_neg hkob] at heq; exact hdisj_ac a _ (orbitSet_self s a) (hmem_c _) heq
            · rw [if_neg hj0] at heq
              by_cases hkob : k = ob
              · rw [if_pos hkob] at heq
                have := pow_eq_pow_of_lt_cycleLen hj1 hob (by simpa using heq)
                omega
              · rw [if_neg hkob] at heq
                exact hdisj_bc _ _ (hmem_b j) (hmem_c _) heq
          · dsimp only [f] at heq; rw [if_pos hj1, if_neg hk1, if_neg hk2] at heq
            by_cases hj0 : j = 0
            · rw [if_pos hj0] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq; exact hne_ac heq
              · rw [if_neg hkobc] at heq
                have := pow_eq_pow_of_lt_cycleLen hoa (by omega) heq
                omega
            · rw [if_neg hj0] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq
                exact hdisj_bc _ c (hmem_b j) (orbitSet_self s c) heq
              · rw [if_neg hkobc] at heq
                exact hdisj_ab _ _ (hmem_a _) (hmem_b j) heq.symm
      · by_cases hj2 : j < ob + oc
        · by_cases hk2 : k < ob + oc
          · dsimp only [f] at heq
            rw [if_neg hj1, if_pos hj2, if_neg (by omega : ¬ k < ob), if_pos hk2] at heq
            by_cases hjob : j = ob
            · rw [if_pos hjob, if_neg (by omega)] at heq
              exact hdisj_bc b _ (orbitSet_self s b) (hmem_c _) heq
            · rw [if_neg hjob, if_neg (by omega)] at heq
              have := pow_eq_pow_of_lt_cycleLen (by omega : j - ob < oc) (by omega : k - ob < oc) heq
              omega
          · dsimp only [f] at heq
            rw [if_neg hj1, if_pos hj2, if_neg (by omega : ¬ k < ob), if_neg hk2] at heq
            by_cases hjob : j = ob
            · rw [if_pos hjob] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq; exact hne_bc heq
              · rw [if_neg hkobc] at heq; exact hdisj_ab _ b (hmem_a _) (orbitSet_self s b) heq.symm
            · rw [if_neg hjob] at heq
              by_cases hkobc : k = ob + oc
              · rw [if_pos hkobc] at heq
                have := pow_eq_pow_of_lt_cycleLen (by omega : j - ob < oc) hoc (by simpa using heq)
                omega
              · rw [if_neg hkobc] at heq
                exact hdisj_ac _ _ (hmem_a _) (hmem_c _) heq.symm
        · dsimp only [f] at heq
          rw [if_neg hj1, if_neg hj2, if_neg (by omega : ¬ k < ob), if_neg (by omega : ¬ k < ob + oc)] at heq
          by_cases hjobc : j = ob + oc
          · rw [if_pos hjobc, if_neg (by omega)] at heq
            exact hdisj_ac _ c (hmem_a _) (orbitSet_self s c) heq.symm
          · rw [if_neg hjobc, if_neg (by omega)] at heq
            have := pow_eq_pow_of_lt_cycleLen (by omega : j - (ob + oc) < oa) (by omega : k - (ob + oc) < oa) heq
            omega
  have hf0 : f 0 = a := by simp [f, hob]
  obtain ⟨hset, hlen, hdist⟩ := orbitSet_eq_image_inj (by omega) hf0 hstep hinj
  have hfc : f (ob + oc) = c := by simp [f]
  have hfob : f ob = b := by
    dsimp only [f]; rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos rfl]
  have hdc : stepDist s' a c = ob + oc := by rw [← hfc]; exact hdist (ob + oc) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · ext y
    rw [hset, Finset.mem_image, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hm := hf_mem k
      split_ifs at hm
      · left; left; exact hm
      · left; right; exact hm
      · left; right; exact hm
      · right; exact hm
      · right; exact hm
      · left; left; exact hm
    · rintro ((hy | hy) | hy)
      · have hy' := mem_orbitSet.mp hy
        by_cases hya : y = a
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩; rw [hf0, hya]
        · have hpos := (stepDist_pos_iff hy').mpr hya
          refine ⟨ob + oc + stepDist s a y, Finset.mem_range.mpr (by have := stepDist_lt hy'; change _ < oa at this; omega), ?_⟩
          dsimp only [f]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show ob + oc + stepDist s a y - (ob + oc) = stepDist s a y by omega, pow_stepDist hy']
      · have hy' := mem_orbitSet.mp hy
        by_cases hyb : y = b
        · refine ⟨ob, Finset.mem_range.mpr (by omega), ?_⟩
          rw [hfob, hyb]
        · have hpos := (stepDist_pos_iff hy').mpr hyb
          have hlt := stepDist_lt hy'
          change stepDist s b y < ob at hlt
          refine ⟨stepDist s b y, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [f]
          rw [if_pos hlt, if_neg (by omega), pow_stepDist hy']
      · have hy' := mem_orbitSet.mp hy
        by_cases hyc : y = c
        · refine ⟨ob + oc, Finset.mem_range.mpr (by omega), ?_⟩; rw [hfc, hyc]
        · have hpos := (stepDist_pos_iff hy').mpr hyc
          have hlt := stepDist_lt hy'
          change stepDist s c y < oc at hlt
          refine ⟨ob + stepDist s c y, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only [f]
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
            Nat.add_sub_cancel_left, pow_stepDist hy']
  · ext y
    rw [mem_betweenCycle, Finset.mem_union, Finset.mem_erase, hdc]
    constructor
    · rintro ⟨hy, hpos, hlt⟩
      have hy_img : y ∈ (Finset.range (ob + oc + oa)).image f := by
        rw [← hset]; exact mem_orbitSet.mpr hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy_img
      rw [Finset.mem_range] at hk
      rw [hdist k hk] at hpos hlt
      by_cases hk1 : k < ob
      · left; dsimp only [f]; rw [if_pos hk1, if_neg (by omega)]; exact hmem_b k
      · by_cases hkob : k = ob
        · left; subst hkob; dsimp only [f]; rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
          exact orbitSet_self s b
        · right
          dsimp only [f]; rw [if_neg hk1, if_pos hlt, if_neg hkob]
          refine ⟨fun e => ?_, hmem_c _⟩
          have hpow := pow_eq_pow_of_lt_cycleLen (by omega : k - ob < oc) hoc
            (by simpa [pow_cycleLen] using e)
          omega
    · rintro (hy | ⟨hyc, hy⟩)
      · have hy' := mem_orbitSet.mp hy
        by_cases hyb : y = b
        · rw [hyb, ← hfob, hdist ob (by omega)]
          exact ⟨mem_orbitSet.mp (hset ▸ Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))),
            hob, by omega⟩
        · have hpos := (stepDist_pos_iff hy').mpr hyb
          have hlt := stepDist_lt hy'
          change stepDist s b y < ob at hlt
          have hfy : f (stepDist s b y) = y := by
            dsimp only [f]; rw [if_pos hlt, if_neg (by omega), pow_stepDist hy']
          rw [← hfy, hdist (stepDist s b y) (by omega)]
          exact ⟨mem_orbitSet.mp (hset ▸ Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))),
            hpos, by omega⟩
      · have hy' := mem_orbitSet.mp hy
        have hpos := (stepDist_pos_iff hy').mpr hyc
        have hlt := stepDist_lt hy'
        change stepDist s c y < oc at hlt
        have hfy : f (ob + stepDist s c y) = y := by
          dsimp only [f]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
            Nat.add_sub_cancel_left, pow_stepDist hy']
        rw [← hfy, hdist (ob + stepDist s c y) (by omega)]
        exact ⟨mem_orbitSet.mp (hset ▸ Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))),
          by omega, by omega⟩
  · intro x hnax hnbx hncx
    refine orbitSet_eq_of_eq_on ?_
    intro y hy
    have hxy := mem_orbitSet.mp hy
    have hna : ¬ s.SameCycle a y := fun h => hnax (h.trans hxy.symm)
    have hnb : ¬ s.SameCycle b y := fun h => hnbx (h.trans hxy.symm)
    have hnc : ¬ s.SameCycle c y := fun h => hncx (h.trans hxy.symm)
    have hya : y ≠ a := fun e => hna (e ▸ Perm.SameCycle.refl s a)
    have hyb : y ≠ b := fun e => hnb (e ▸ Perm.SameCycle.refl s b)
    have hyc : y ≠ c := fun e => hnc (e ▸ Perm.SameCycle.refl s c)
    dsimp only [s', Perm.mul_apply]
    rw [cyc3_apply_other hya hyb hyc]

end ClassicalOrbits

/-! ### Part 4B: Chapuy forward and backward loops -/

section ClassicalChapuy
open Classical

private lemma swap_conj {N : ℕ} (p : Perm (Fin N)) (a b : Fin N) :
    p * Equiv.swap a b * p⁻¹ = Equiv.swap (p a) (p b) := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
  rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p x) = x by simp]
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
        Equiv.swap_apply_of_ne_of_ne (fun e => hxa (p.injective e)) (fun e => hxb (p.injective e))]

private lemma cyc3_conj {N : ℕ} (p : Perm (Fin N)) (a b c : Fin N) :
    p * cyc3 a b c * p⁻¹ = cyc3 (p a) (p b) (p c) := by
  dsimp only [cyc3]
  calc p * (Equiv.swap a b * Equiv.swap b c) * p⁻¹
      = (p * Equiv.swap a b * p⁻¹) * (p * Equiv.swap b c * p⁻¹) := by group
    _ = Equiv.swap (p a) (p b) * Equiv.swap (p b) (p c) := by rw [swap_conj, swap_conj]

private lemma cyc3_eq {N : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : Fin N}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) : cyc3 a₁ b₁ c₁ = cyc3 a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

private lemma conj_pow_perm {N : ℕ} (p r : Perm (Fin N)) (m : ℕ) :
    (p * r * p⁻¹) ^ m = p * r ^ m * p⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ', ih]; group

private lemma cycleLen_conj {N : ℕ} (p s : Perm (Fin N)) (u : Fin N) :
    cycleLen (p * s * p⁻¹) (p u) = cycleLen s u := by
  have hiff : ∀ k, ((p * s * p⁻¹) ^ k) (p u) = p u ↔ (s ^ k) u = u := fun k => by
    rw [conj_pow_perm, Perm.mul_apply, Perm.mul_apply,
      show p⁻¹ (p u) = u by simp, p.injective.eq_iff]
  apply le_antisymm
  · exact cycleLen_le (cycleLen_pos s u) ((hiff _).mpr (pow_cycleLen s u))
  · exact cycleLen_le (cycleLen_pos _ _) ((hiff _).mp (pow_cycleLen _ _))

private lemma stepDist_conj {N : ℕ} (p s : Perm (Fin N)) (u y : Fin N) :
    stepDist (p * s * p⁻¹) (p u) (p y) = stepDist s u y := by
  by_cases h : s.SameCycle u y
  · have hlt : stepDist s u y < cycleLen (p * s * p⁻¹) (p u) := by
      rw [cycleLen_conj]; exact stepDist_lt h
    apply stepDist_eq_of_lt hlt
    rw [conj_pow_perm, Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p u) = u by simp, pow_stepDist h]
  · have h' : ¬ (p * s * p⁻¹).SameCycle (p u) (p y) := fun hc => by
      have := Perm.sameCycle_conj.mp hc
      simp only [show p⁻¹ (p u) = u by simp, show p⁻¹ (p y) = y by simp] at this
      exact h this
    dsimp only [stepDist]
    rw [dif_neg h, dif_neg h']

private lemma betweenCycle_conj {N : ℕ} (p s : Perm (Fin N)) (u v : Fin N) :
    betweenCycle (p * s * p⁻¹) (p u) (p v) = (betweenCycle s u v).image p := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
  simp only [mem_betweenCycle, Finset.mem_image, p.injective.eq_iff, exists_eq_right,
    stepDist_conj]
  constructor
  · rintro ⟨hsc, h1, h2⟩
    have := Perm.sameCycle_conj.mp hsc
    simp only [show p⁻¹ (p u) = u by simp, show p⁻¹ (p x) = x by simp] at this
    exact ⟨this, h1, h2⟩
  · rintro ⟨hsc, h1, h2⟩
    exact ⟨hsc.conj, h1, h2⟩

private lemma orbitCount_conj {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : FullCycle r)
    (hp : FullCycle (p * r * p⁻¹)) (hp0 : p 0 = 0) (s : Perm (Fin N)) :
    orbitCount (p * s * p⁻¹) = orbitCount s := by
  rw [orbitCount_eq_card_orbitMins hp, orbitCount_eq_card_orbitMins hr,
    orbitMins_conj hr hp hp0 s, Finset.card_image_of_injective _ p.injective]

noncomputable def pickMinPos {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (S : Finset (Fin N)) (hS : S.Nonempty) : Fin N :=
  (pos hr).symm ((S.image (pos hr)).min' (hS.image (pos hr)))

private lemma pickMinPos_mem {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {S : Finset (Fin N)} (hS : S.Nonempty) : pickMinPos hr S hS ∈ S := by
  have hm := Finset.min'_mem (S.image (pos hr)) (hS.image (pos hr))
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hm
  have heq : pickMinPos hr S hS = y := (pos hr).injective (by
    dsimp only [pickMinPos]; rw [Equiv.apply_symm_apply, hy_eq])
  rwa [heq]

private lemma pos_pickMinPos_le {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {y : Fin N} (hy : y ∈ S) :
    pos hr (pickMinPos hr S hS) ≤ pos hr y := by
  dsimp only [pickMinPos]; rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)

private lemma pickMinPos_eq {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {m : Fin N} (hm : m ∈ S)
    (hle : ∀ y ∈ S, pos hr m ≤ pos hr y) : pickMinPos hr S hS = m := by
  apply (pos hr).injective
  exact le_antisymm (pos_pickMinPos_le hr hS hm) (hle _ (pickMinPos_mem hr hS))

private lemma pickMinPos_conj_eq {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : FullCycle r)
    (hp : FullCycle (p * r * p⁻¹)) (hp0 : p 0 = 0) {S S' : Finset (Fin N)}
    (hSeq : S' = S.image p) (hS : S.Nonempty) (hS' : S'.Nonempty) :
    pickMinPos hp S' hS' = p (pickMinPos hr S hS) := by
  subst hSeq
  have hpos : ∀ z, pos hp (p z) = pos hr z := fun z => by
    rw [pos_conj_perm hr hp hp0, Perm.mul_apply]; simp
  refine pickMinPos_eq hp hS' (Finset.mem_image_of_mem p (pickMinPos_mem hr hS)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [hpos, hpos]
  exact pos_pickMinPos_le hr hS hx

noncomputable def pickMaxPos {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    (S : Finset (Fin N)) (hS : S.Nonempty) : Fin N :=
  (pos hr).symm ((S.image (pos hr)).max' (hS.image (pos hr)))

private lemma pickMaxPos_mem {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {S : Finset (Fin N)} (hS : S.Nonempty) : pickMaxPos hr S hS ∈ S := by
  have hm := Finset.max'_mem (S.image (pos hr)) (hS.image (pos hr))
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hm
  have heq : pickMaxPos hr S hS = y := (pos hr).injective (by
    dsimp only [pickMaxPos]; rw [Equiv.apply_symm_apply, hy_eq])
  rwa [heq]

private lemma le_pos_pickMaxPos {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {y : Fin N} (hy : y ∈ S) :
    pos hr y ≤ pos hr (pickMaxPos hr S hS) := by
  dsimp only [pickMaxPos]; rw [Equiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hy)

private lemma pickMaxPos_eq {N : ℕ} [NeZero N] {r : Perm (Fin N)} (hr : FullCycle r)
    {S : Finset (Fin N)} (hS : S.Nonempty) {m : Fin N} (hm : m ∈ S)
    (hge : ∀ y ∈ S, pos hr y ≤ pos hr m) : pickMaxPos hr S hS = m := by
  apply (pos hr).injective
  exact le_antisymm (hge _ (pickMaxPos_mem hr hS)) (le_pos_pickMaxPos hr hS hm)

private lemma pickMaxPos_conj_eq {N : ℕ} [NeZero N] {r p : Perm (Fin N)} (hr : FullCycle r)
    (hp : FullCycle (p * r * p⁻¹)) (hp0 : p 0 = 0) {S S' : Finset (Fin N)}
    (hSeq : S' = S.image p) (hS : S.Nonempty) (hS' : S'.Nonempty) :
    pickMaxPos hp S' hS' = p (pickMaxPos hr S hS) := by
  subst hSeq
  have hpos : ∀ z, pos hp (p z) = pos hr z := fun z => by
    rw [pos_conj_perm hr hp hp0, Perm.mul_apply]; simp
  refine pickMaxPos_eq hp hS' (Finset.mem_image_of_mem p (pickMaxPos_mem hr hS)) ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [hpos, hpos]
  exact le_pos_pickMaxPos hr hS hx

noncomputable def fwdNext {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if hr : FullCycle r then
    let c := orbitMin hr s τ
    if _hτ : τ ≠ c then
      let S := (betweenCycle s c τ).filter (fun u => pos hr τ < pos hr u)
      if hS : S.Nonempty then
        let c' := pickMinPos hr S hS
        (r * cyc3 c τ c', s * cyc3 c τ c')
      else (r, s)
    else (r, s)
  else (r, s)

private lemma fwdNext_eq {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (hr : FullCycle r) (hτ : τ ≠ orbitMin hr s τ)
    (hS : ((betweenCycle s (orbitMin hr s τ) τ).filter (fun u => pos hr τ < pos hr u)).Nonempty) :
    let c := orbitMin hr s τ
    let S := (betweenCycle s c τ).filter (fun u => pos hr τ < pos hr u)
    let c' := pickMinPos hr S hS
    fwdNext r s τ = (r * cyc3 c τ c', s * cyc3 c τ c') := by
  dsimp only [fwdNext]
  rw [dif_pos hr, dif_pos hτ, dif_pos hS]

private lemma fwdNext_conj {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    fwdNext (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (fwdNext r s τ).1 * p⁻¹, p * (fwdNext r s τ).2 * p⁻¹) := by
  by_cases hr : FullCycle r
  · have hp : FullCycle (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    have hc_eq : orbitMin hp (p * s * p⁻¹) (p τ) = p (orbitMin hr s τ) :=
      orbitMin_conj hr hp hp0 s τ
    have hpos : ∀ z, pos hp (p z) = pos hr z := fun z => by
      rw [pos_conj_perm hr hp hp0, Perm.mul_apply]; simp
    have hS_eq : (betweenCycle (p * s * p⁻¹) (orbitMin hp (p * s * p⁻¹) (p τ)) (p τ)).filter
        (fun u => pos hp (p τ) < pos hp u) =
        ((betweenCycle s (orbitMin hr s τ) τ).filter (fun u => pos hr τ < pos hr u)).image p := by
      rw [hc_eq, betweenCycle_conj]
      ext y
      obtain ⟨x, rfl⟩ : ∃ x, p x = y := ⟨p⁻¹ y, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_image, p.injective.eq_iff, exists_eq_right, hpos]
    by_cases hτ : τ ≠ orbitMin hr s τ
    · have hτp : p τ ≠ orbitMin hp (p * s * p⁻¹) (p τ) := by
        rw [hc_eq]; exact fun e => hτ (p.injective e)
      set S := (betweenCycle s (orbitMin hr s τ) τ).filter (fun u => pos hr τ < pos hr u)
      set Sp := (betweenCycle (p * s * p⁻¹) (orbitMin hp (p * s * p⁻¹) (p τ)) (p τ)).filter
        (fun u => pos hp (p τ) < pos hp u)
      by_cases hS : S.Nonempty
      · have hSp : Sp.Nonempty := by rw [hS_eq]; exact hS.image p
        rw [fwdNext_eq hp hτp hSp, fwdNext_eq hr hτ hS]
        have hc' : pickMinPos hp Sp hSp = p (pickMinPos hr S hS) :=
          pickMinPos_conj_eq hr hp hp0 hS_eq hS hSp
        have hcyc : cyc3 (orbitMin hp (p * s * p⁻¹) (p τ)) (p τ) (pickMinPos hp Sp hSp) =
            p * cyc3 (orbitMin hr s τ) τ (pickMinPos hr S hS) * p⁻¹ := by
          rw [cyc3_eq hc_eq rfl hc', cyc3_conj]
        dsimp only [S, Sp] at hcyc
        ext1 <;> dsimp only <;> rw [hcyc] <;> group
      · have hSp : ¬ Sp.Nonempty := fun h => hS (by
          rw [hS_eq] at h; obtain ⟨y, hy⟩ := h; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
        dsimp only [fwdNext]
        rw [dif_pos hp, dif_pos hτp, dif_neg hSp, dif_pos hr, dif_pos hτ, dif_neg hS]
    · have hτp : ¬ p τ ≠ orbitMin hp (p * s * p⁻¹) (p τ) := by
        rw [hc_eq]; intro hne; exact hτ (fun e => hne (congrArg p e))
      dsimp only [fwdNext]
      rw [dif_pos hp, dif_neg hτp, dif_pos hr, dif_neg hτ]
  · have hp : ¬ FullCycle (p * r * p⁻¹) := fun h => hr (by
      have hr_eq : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [hr_eq]
      exact ⟨h.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact h.2 w⟩)
    dsimp only [fwdNext]
    rw [dif_neg hp, dif_neg hr]

noncomputable def fwdCond {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  (∃ hr : FullCycle r, τ ≠ orbitMin hr s τ) ∧ N - orbitCount (fwdNext r s τ).2 < N - orbitCount s

noncomputable def fwdLoop {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if h : fwdCond r s τ then
    let _ := h
    fwdLoop (fwdNext r s τ).1 (fwdNext r s τ).2 τ
  else (r, s)
termination_by N - orbitCount s
decreasing_by exact h.2

private lemma fwdCond_conj {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    fwdCond (p * r * p⁻¹) (p * s * p⁻¹) (p τ) ↔ fwdCond r s τ := by
  dsimp only [fwdCond]
  constructor
  · rintro ⟨⟨hp, hτp⟩, hlt⟩
    have hr : FullCycle r := by
      have : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [this]
      exact ⟨hp.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact hp.2 w⟩
    have hτ : τ ≠ orbitMin hr s τ := fun e => hτp (by
      rw [orbitMin_conj hr hp hp0 s τ]; exact congrArg p e)
    rw [fwdNext_conj hp0, orbitCount_conj hr hp hp0, orbitCount_conj hr hp hp0] at hlt
    exact ⟨⟨hr, hτ⟩, hlt⟩
  · rintro ⟨⟨hr, hτ⟩, hlt⟩
    have hp : FullCycle (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    have hτp : p τ ≠ orbitMin hp (p * s * p⁻¹) (p τ) := by
      rw [orbitMin_conj hr hp hp0 s τ]; exact fun e => hτ (p.injective e)
    refine ⟨⟨hp, hτp⟩, ?_⟩
    rw [fwdNext_conj hp0, orbitCount_conj hr hp hp0, orbitCount_conj hr hp hp0]
    exact hlt

private lemma fwdLoop_conj {N : ℕ} [NeZero N] (r s p : Perm (Fin N)) (hp0 : p 0 = 0) (τ : Fin N) :
    fwdLoop (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (fwdLoop r s τ).1 * p⁻¹, p * (fwdLoop r s τ).2 * p⁻¹) := by
  conv_lhs => rw [fwdLoop]
  conv_rhs => rw [fwdLoop]
  by_cases h : fwdCond r s τ
  · have hp : fwdCond (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := (fwdCond_conj hp0 τ).mpr h
    rw [dif_pos hp, dif_pos h, fwdNext_conj hp0]
    exact fwdLoop_conj (fwdNext r s τ).1 (fwdNext r s τ).2 p hp0 τ
  · have hp : ¬ fwdCond (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := by
      rw [fwdCond_conj hp0 τ]; exact h
    rw [dif_neg hp, dif_neg h]
termination_by N - orbitCount s
decreasing_by exact h.2

noncomputable def bwdNext {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if hr : FullCycle r then
    let mτ := orbitMin hr s τ
    let S₁ := (orbitMins hr s).erase mτ
    if h1 : S₁.Nonempty then
      let b := pickMaxPos hr S₁ h1
      let S₂ := S₁.erase b
      if h2 : S₂.Nonempty then
        let a := pickMaxPos hr S₂ h2
        (r * cyc3 a b τ, s * cyc3 a b τ)
      else (r, s)
    else (r, s)
  else (r, s)

private lemma bwdNext_eq {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (hr : FullCycle r)
    (h1 : ((orbitMins hr s).erase (orbitMin hr s τ)).Nonempty)
    (h2 : (((orbitMins hr s).erase (orbitMin hr s τ)).erase
      (pickMaxPos hr ((orbitMins hr s).erase (orbitMin hr s τ)) h1)).Nonempty) :
    let mτ := orbitMin hr s τ
    let S₁ := (orbitMins hr s).erase mτ
    let b := pickMaxPos hr S₁ h1
    let S₂ := S₁.erase b
    let a := pickMaxPos hr S₂ h2
    bwdNext r s τ = (r * cyc3 a b τ, s * cyc3 a b τ) := by
  dsimp only [bwdNext]
  rw [dif_pos hr, dif_pos h1, dif_pos h2]

private lemma image_erase_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S : Finset α) (x : α) :
    (S.image f).erase (f x) = (S.erase x).image f := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hy, ⟨a, ha, rfl⟩⟩
    exact ⟨a, ⟨fun e => hy (congrArg f e), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
    exact ⟨fun e => hax (hf e), ⟨a, ha, rfl⟩⟩

private lemma bwdNext_conj {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    bwdNext (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (bwdNext r s τ).1 * p⁻¹, p * (bwdNext r s τ).2 * p⁻¹) := by
  by_cases hr : FullCycle r
  · have hp : FullCycle (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    have hc_eq : orbitMin hp (p * s * p⁻¹) (p τ) = p (orbitMin hr s τ) :=
      orbitMin_conj hr hp hp0 s τ
    have hmins_eq : orbitMins hp (p * s * p⁻¹) = (orbitMins hr s).image p :=
      orbitMins_conj hr hp hp0 s
    set S₁ := (orbitMins hr s).erase (orbitMin hr s τ)
    set S₁p := (orbitMins hp (p * s * p⁻¹)).erase (orbitMin hp (p * s * p⁻¹) (p τ))
    have hS₁_eq : S₁p = S₁.image p := by
      dsimp only [S₁p, S₁]
      rw [hmins_eq, hc_eq, image_erase_inj p.injective]
    by_cases h1 : S₁.Nonempty
    · have h1p : S₁p.Nonempty := by rw [hS₁_eq]; exact h1.image p
      have hb_eq : pickMaxPos hp S₁p h1p = p (pickMaxPos hr S₁ h1) :=
        pickMaxPos_conj_eq hr hp hp0 hS₁_eq h1 h1p
      set S₂ := S₁.erase (pickMaxPos hr S₁ h1)
      set S₂p := S₁p.erase (pickMaxPos hp S₁p h1p)
      have hS₂_eq : S₂p = S₂.image p := by
        dsimp only [S₂p, S₂]
        rw [hb_eq, hS₁_eq, image_erase_inj p.injective]
      by_cases h2 : S₂.Nonempty
      · have h2p : S₂p.Nonempty := by rw [hS₂_eq]; exact h2.image p
        have ha_eq : pickMaxPos hp S₂p h2p = p (pickMaxPos hr S₂ h2) :=
          pickMaxPos_conj_eq hr hp hp0 hS₂_eq h2 h2p
        rw [bwdNext_eq hp h1p h2p, bwdNext_eq hr h1 h2]
        have hcyc : cyc3 (pickMaxPos hp S₂p h2p) (pickMaxPos hp S₁p h1p) (p τ) =
            p * cyc3 (pickMaxPos hr S₂ h2) (pickMaxPos hr S₁ h1) τ * p⁻¹ := by
          rw [cyc3_eq ha_eq hb_eq rfl, cyc3_conj]
        dsimp only [S₁, S₂, S₁p, S₂p] at hcyc
        ext1 <;> dsimp only <;> rw [hcyc] <;> group
      · have h2p : ¬ S₂p.Nonempty := fun h => h2 (by
          rw [hS₂_eq] at h; obtain ⟨y, hy⟩ := h; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
        dsimp only [bwdNext]
        rw [dif_pos hp, dif_pos h1p, dif_neg h2p, dif_pos hr, dif_pos h1, dif_neg h2]
    · have h1p : ¬ S₁p.Nonempty := fun h => h1 (by
        rw [hS₁_eq] at h; obtain ⟨y, hy⟩ := h; obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy; exact ⟨x, hx⟩)
      dsimp only [bwdNext]
      rw [dif_pos hp, dif_neg h1p, dif_pos hr, dif_neg h1]
  · have hp : ¬ FullCycle (p * r * p⁻¹) := fun h => hr (by
      have hr_eq : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [hr_eq]
      exact ⟨h.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact h.2 w⟩)
    dsimp only [bwdNext]
    rw [dif_neg hp, dif_neg hr]

noncomputable def bwdCond {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  FullCycle r ∧ 1 < orbitCount s ∧ orbitCount (bwdNext r s τ).2 < orbitCount s

noncomputable def bwdLoop {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) :
    Perm (Fin N) × Perm (Fin N) :=
  if h : bwdCond r s τ then
    let _ := h
    bwdLoop (bwdNext r s τ).1 (bwdNext r s τ).2 τ
  else (r, s)
termination_by orbitCount s
decreasing_by exact h.2.2

private lemma bwdCond_conj {N : ℕ} [NeZero N] {r s p : Perm (Fin N)} (hp0 : p 0 = 0) (τ : Fin N) :
    bwdCond (p * r * p⁻¹) (p * s * p⁻¹) (p τ) ↔ bwdCond r s τ := by
  dsimp only [bwdCond]
  constructor
  · rintro ⟨hp, hgt, hlt⟩
    have hr : FullCycle r := by
      have : r = p⁻¹ * (p * r * p⁻¹) * (p⁻¹)⁻¹ := by group
      rw [this]
      exact ⟨hp.1.conj, fun x => by
        obtain ⟨w, rfl⟩ : ∃ w, p⁻¹ w = x := ⟨p x, by simp⟩
        rw [Perm.mul_apply, Perm.mul_apply, inv_inv, show p (p⁻¹ w) = w by simp, p⁻¹.injective.ne_iff]
        exact hp.2 w⟩
    rw [bwdNext_conj hp0, orbitCount_conj hr hp hp0, orbitCount_conj hr hp hp0] at hlt
    rw [orbitCount_conj hr hp hp0] at hgt
    exact ⟨hr, hgt, hlt⟩
  · rintro ⟨hr, hgt, hlt⟩
    have hp : FullCycle (p * r * p⁻¹) := ⟨hr.1.conj, fun x => by
      obtain ⟨w, rfl⟩ : ∃ w, p w = x := ⟨p⁻¹ x, by simp⟩
      rw [Perm.mul_apply, Perm.mul_apply, show p⁻¹ (p w) = w by simp, p.injective.ne_iff]
      exact hr.2 w⟩
    refine ⟨hp, ?_, ?_⟩
    · rw [orbitCount_conj hr hp hp0]; exact hgt
    · rw [bwdNext_conj hp0, orbitCount_conj hr hp hp0, orbitCount_conj hr hp hp0]; exact hlt

private lemma bwdLoop_conj {N : ℕ} [NeZero N] (r s p : Perm (Fin N)) (hp0 : p 0 = 0) (τ : Fin N) :
    bwdLoop (p * r * p⁻¹) (p * s * p⁻¹) (p τ) =
      (p * (bwdLoop r s τ).1 * p⁻¹, p * (bwdLoop r s τ).2 * p⁻¹) := by
  conv_lhs => rw [bwdLoop]
  conv_rhs => rw [bwdLoop]
  by_cases h : bwdCond r s τ
  · have hp : bwdCond (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := (bwdCond_conj hp0 τ).mpr h
    rw [dif_pos hp, dif_pos h, bwdNext_conj hp0]
    exact bwdLoop_conj (bwdNext r s τ).1 (bwdNext r s τ).2 p hp0 τ
  · have hp : ¬ bwdCond (p * r * p⁻¹) (p * s * p⁻¹) (p τ) := by
      rw [bwdCond_conj hp0 τ]; exact h
    rw [dif_neg hp, dif_neg h]
termination_by orbitCount s
decreasing_by exact h.2.2

def FwdInv {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  ∃ hr : FullCycle r,
    2 ≤ N ∧
    Odd (orbitCount s) ∧
    τ ≠ 0 ∧
    (∀ m ∈ orbitMins hr s, m ≠ orbitMin hr s τ → pos hr m < pos hr (orbitMin hr s τ)) ∧
    (τ = orbitMin hr s τ ∨ pos hr τ < pos hr (s⁻¹ τ))

def BwdInv {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) : Prop :=
  ∃ hr : FullCycle r,
    2 ≤ N ∧
    Odd (orbitCount s) ∧
    τ ≠ 0 ∧
    (∀ m ∈ orbitMins hr s, m ≠ orbitMin hr s τ → pos hr m < pos hr (orbitMin hr s τ)) ∧
    ((s⁻¹ τ = τ ∧ τ = orbitMin hr s τ) ∨ pos hr τ < pos hr (s⁻¹ τ))

private lemma fwdInv_to_bwdInv {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (h : FwdInv r s τ) : BwdInv r s τ := by
  rcases h with ⟨hr, hN, hodd, hτ0, hord, hdrop⟩
  refine ⟨hr, hN, hodd, hτ0, hord, ?_⟩
  rcases hdrop with heq | hlt
  · by_cases hsτ : s⁻¹ τ = τ
    · exact Or.inl ⟨hsτ, heq⟩
    · right
      have hsc : s.SameCycle τ (s⁻¹ τ) := Perm.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl s τ)
      have hle : pos hr τ ≤ pos hr (s⁻¹ τ) := by
        conv_lhs => rw [heq]
        exact pos_orbitMin_le hr hsc
      exact lt_of_le_of_ne hle (fun e => hsτ ((pos hr).injective e).symm)
  · exact Or.inr hlt

private lemma inv_apply_mem_between {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (hr : FullCycle r) (hτ : τ ≠ orbitMin hr s τ) (hlt : pos hr τ < pos hr (s⁻¹ τ)) :
    s⁻¹ τ ∈ betweenCycle s (orbitMin hr s τ) τ := by
  set c := orbitMin hr s τ
  have hcτ : s.SameCycle c τ := (orbitMin_sameCycle hr s τ).symm
  have hsc : s.SameCycle c (s⁻¹ τ) := Perm.sameCycle_symm_apply_right.mpr hcτ
  have hne_c : s⁻¹ τ ≠ c := fun e => by
    have h1 : pos hr c ≤ pos hr τ := pos_orbitMin_le hr (Perm.SameCycle.refl s τ)
    rw [e] at hlt
    exact absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _)
  have hpos : 0 < stepDist s c (s⁻¹ τ) := (stepDist_pos_iff hsc).mpr hne_c
  have hτ_pos : 0 < stepDist s c τ := (stepDist_pos_iff hcτ).mpr hτ
  have hpow : (s ^ (stepDist s c τ - 1)) c = s⁻¹ τ := by
    apply s.injective
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hτ_pos, pow_stepDist hcτ]
    simp
  have hdist : stepDist s c (s⁻¹ τ) = stepDist s c τ - 1 :=
    stepDist_eq_of_lt (by have := stepDist_lt hcτ; omega) hpow
  rw [mem_betweenCycle]
  exact ⟨hsc, hpos, by omega⟩

private lemma fwdStep_spec {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (h : FwdInv r s τ) (hne : ∀ hr : FullCycle r, τ ≠ orbitMin hr s τ) :
    fwdCond r s τ ∧
      FwdInv (fwdNext r s τ).1 (fwdNext r s τ).2 τ ∧
      bwdCond (fwdNext r s τ).1 (fwdNext r s τ).2 τ ∧
      bwdNext (fwdNext r s τ).1 (fwdNext r s τ).2 τ = (r, s) := by
  rcases h with ⟨hr, hN, hodd, hτ0, hord, hdrop⟩
  have hτ : τ ≠ orbitMin hr s τ := hne hr
  have hlt : pos hr τ < pos hr (s⁻¹ τ) := by
    rcases hdrop with heq | hlt
    · exact absurd heq hτ
    · exact hlt
  set c := orbitMin hr s τ
  set S := (betweenCycle s c τ).filter (fun u => pos hr τ < pos hr u)
  have hS : S.Nonempty := ⟨s⁻¹ τ, Finset.mem_filter.mpr ⟨inv_apply_mem_between hr hτ hlt, hlt⟩⟩
  set c' := pickMinPos hr S hS
  have hc'_mem : c' ∈ S := pickMinPos_mem hr hS
  obtain ⟨hc'_bet, hτc'⟩ := Finset.mem_filter.mp hc'_mem
  have hcτ : s.SameCycle c τ := (orbitMin_sameCycle hr s τ).symm
  have hcτ_pos : pos hr c < pos hr τ :=
    lt_of_le_of_ne (pos_orbitMin_le hr (Perm.SameCycle.refl s τ)) (fun e => hτ ((pos hr).injective e).symm)
  set pa := (pos hr c).val
  set pb := (pos hr τ).val
  set pc := (pos hr c').val
  have hpab : pa < pb := hcτ_pos
  have hpbc : pb < pc := hτc'
  have hpcN : pc < N := (pos hr c').isLt
  set hb : pa < pb ∧ pb < pc ∧ pc < N := ⟨hpab, hpbc, hpcN⟩
  set f := blockSwap pa pb pc hb
  obtain ⟨hr', hpos'⟩ := blockSwap_pos_eq hN hr hcτ_pos hτc'
  set r' := r * cyc3 c τ c'
  set s' := s * cyc3 c τ c'
  have hfwd_eq : fwdNext r s τ = (r', s') := fwdNext_eq hr hτ hS
  have hpos_val : ∀ z, (pos hr' z).val = (f (pos hr z)).val := fun z => by
    rw [hpos', Perm.mul_apply]
  obtain ⟨⟨hd'_pos, hd'_lt, hdτ_lt⟩, horb_c, horb_τ, horb_c', horb_other⟩ :=
    sameCycle_split s hcτ hc'_bet
  have hc'min_val : ∀ y ∈ orbitSet s' c', (pos hr' c').val ≤ (pos hr' y).val ∧
      (y ≠ c' → (pos hr' c').val < (pos hr' y).val) := by
    intro y hy
    by_cases hyc' : y = c'
    · subst hyc'; exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have hc'pos : (pos hr' c').val = pa + (pc - pb) := by
        rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
      rw [horb_c', Finset.mem_filter] at hy
      obtain ⟨_, hysc, hy0 | ⟨h0y, hyd'⟩⟩ := hy
      · exfalso
        have h1 := pow_stepDist hysc
        rw [hy0, pow_stepDist (mem_betweenCycle.mp hc'_bet).1] at h1
        exact hyc' h1.symm
      · have hy_not_le : ¬ (pos hr y).val ≤ pa := by
          have : pa ≤ (pos hr y).val := pos_orbitMin_le hr ((orbitMin_sameCycle hr s τ).trans hysc)
          have hyc : y ≠ c := fun e => by
            have : stepDist s c y = 0 := by rw [e, stepDist_self]
            omega
          have hne_pa : (pos hr y).val ≠ pa := fun e => hyc ((pos hr).injective (Fin.ext e))
          omega
        have hy_lt_pb_or_gt_pc : (pos hr y).val < pb ∨ pc < (pos hr y).val := by
          have hy_bet : y ∈ betweenCycle s c τ := mem_betweenCycle.mpr ⟨hysc, h0y, lt_trans hyd' hd'_lt⟩
          have hy_ne_τ : y ≠ τ := fun e => by
            have : stepDist s c y = stepDist s c τ := by rw [e]
            omega
          have hne_pb : (pos hr y).val ≠ pb := fun e => hy_ne_τ ((pos hr).injective (Fin.ext e))
          by_contra hcon
          have h1 : pb < (pos hr y).val := by omega
          have h2 : (pos hr y).val ≤ pc := by omega
          have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy_bet, h1⟩
          have := pos_pickMinPos_le hr hS hyS
          change pc ≤ (pos hr y).val at this
          have : (pos hr y).val = pc := by omega
          exact hyc' ((pos hr).injective (Fin.ext this))
        have hypos : pa + (pc - pb) < (pos hr' y).val := by
          rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]
          rcases hy_lt_pb_or_gt_pc with hlt1 | hgt1 <;> split_ifs <;> omega
        rw [hc'pos]
        exact ⟨le_of_lt hypos, fun _ => hypos⟩
  have hc'_in_mins : c' ∈ orbitMins hr' s' := by
    simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    exact (hc'min_val y (mem_orbitSet.mpr hy)).1
  have hcmin_val : ∀ y ∈ orbitSet s' c, (pos hr' c).val ≤ (pos hr' y).val := by
    intro y hy
    rw [horb_c, Finset.mem_filter] at hy
    obtain ⟨_, hysc, _⟩ := hy
    have hle : pa ≤ (pos hr y).val := pos_orbitMin_le hr ((orbitMin_sameCycle hr s τ).trans hysc)
    rw [hpos_val, hpos_val]; dsimp only [f]; rw [blockSwap_val, blockSwap_val]
    split_ifs <;> omega
  have hc_in_mins : c ∈ orbitMins hr' s' := by
    simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    exact hcmin_val y (mem_orbitSet.mpr hy)
  set mτ' := orbitMin hr' s' τ
  have hmτ'_gt : (pos hr' c').val < (pos hr' mτ').val := by
    have hc'pos : (pos hr' c').val = pa + (pc - pb) := by
      rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
    have hm_mem : mτ' ∈ orbitSet s' τ := orbitMin_mem_orbitSet hr' s' τ
    rw [horb_τ, Finset.mem_filter] at hm_mem
    obtain ⟨_, hmsc, hmeq | ⟨hm1, hm2⟩⟩ := hm_mem
    · have hmτ : mτ' = τ := by
        have := pow_stepDist hmsc
        rw [hmeq, pow_stepDist hcτ] at this
        exact this.symm
      have hmpos : (pos hr' mτ').val = pc := by
        rw [hmτ, hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
      rw [hc'pos, hmpos]; omega
    · have hm_bet : mτ' ∈ betweenCycle s c τ := mem_betweenCycle.mpr ⟨hmsc, lt_trans hd'_pos hm1, hm2⟩
      have hm_ne_c : mτ' ≠ c := fun e => by
        have : stepDist s c mτ' = 0 := by rw [e, stepDist_self]
        omega
      have hm_ne_c' : mτ' ≠ c' := fun e => by
        have : stepDist s c mτ' = stepDist s c c' := by rw [e]
        omega
      have hm_ne_τ : mτ' ≠ τ := fun e => by
        have : stepDist s c mτ' = stepDist s c τ := by rw [e]
        omega
      have hpa_lt : pa < (pos hr mτ').val :=
        lt_of_le_of_ne (pos_orbitMin_le hr ((orbitMin_sameCycle hr s τ).trans hmsc))
          (fun e => hm_ne_c ((pos hr).injective (Fin.ext e.symm)))
      have hne_pb : (pos hr mτ').val ≠ pb := fun e => hm_ne_τ ((pos hr).injective (Fin.ext e))
      have hm_lt_or_gt : (pos hr mτ').val < pb ∨ pc < (pos hr mτ').val := by
        by_contra hcon
        have h1 : pb < (pos hr mτ').val := by omega
        have h2 : (pos hr mτ').val ≤ pc := by omega
        have hmS : mτ' ∈ S := Finset.mem_filter.mpr ⟨hm_bet, h1⟩
        have := pos_pickMinPos_le hr hS hmS
        change pc ≤ (pos hr mτ').val at this
        exact hm_ne_c' ((pos hr).injective (Fin.ext (by omega)))
      have hmpos : pa + (pc - pb) < (pos hr' mτ').val := by
        rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]
        rcases hm_lt_or_gt with h1 | h1 <;> split_ifs <;> omega
      rw [hc'pos]; exact hmpos
  have hc_pos' : (pos hr' c).val = pa := by
    rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hc'_pos' : (pos hr' c').val = pa + (pc - pb) := by
    rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hother_min : ∀ x, ¬ s.SameCycle c x →
      orbitMin hr' s' x = orbitMin hr s x ∧ (pos hr' (orbitMin hr s x)).val < pa := by
    intro x hncx
    set mx := orbitMin hr s x
    have hne_c : mx ≠ c := fun e => hncx (by rw [← e]; exact (orbitMin_sameCycle hr s x).symm)
    have hmx_lt : (pos hr mx).val < pa := hord mx (orbitMin_mem_orbitMins hr s x) hne_c
    have hhorb := horb_other x hncx
    have hmx_in : mx ∈ orbitMins hr' s' := by
      simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      have hxs : s'.SameCycle x mx :=
        mem_orbitSet.mp (hhorb ▸ mem_orbitSet.mpr (orbitMin_sameCycle hr s x))
      have hy_s' : s'.SameCycle x y := hxs.trans hy
      have hy_s : s.SameCycle x y := mem_orbitSet.mp (hhorb ▸ mem_orbitSet.mpr hy_s')
      have hle : (pos hr mx).val ≤ (pos hr y).val := pos_orbitMin_le hr hy_s
      change (pos hr' mx).val ≤ (pos hr' y).val
      rw [hpos_val, hpos_val]; dsimp only [f]; rw [blockSwap_val, blockSwap_val]
      split_ifs <;> omega
    have hpos_mx : (pos hr' mx).val = (pos hr mx).val := by
      rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
    exact ⟨orbitMin_eq_of_mem_orbitMins hr' hmx_in (mem_orbitSet.mp (hhorb ▸ mem_orbitSet.mpr (orbitMin_sameCycle hr s x))),
      hpos_mx ▸ hmx_lt⟩
  have hmins_eq : orbitMins hr' s' = insert c' (insert mτ' (orbitMins hr s)) := by
    ext m
    rw [Finset.mem_insert, Finset.mem_insert, mem_orbitMins_iff hr', mem_orbitMins_iff hr]
    constructor
    · intro hm
      by_cases hmc : s.SameCycle c m
      · have htot : m ∈ orbitSet s' c ∨ m ∈ orbitSet s' τ ∨ m ∈ orbitSet s' c' := by
          rw [horb_c, horb_τ, horb_c', Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          set dm := stepDist s c m
          by_cases h0 : dm = 0
          · left; exact ⟨Finset.mem_univ _, hmc, Or.inl h0⟩
          · by_cases hlt1 : dm < stepDist s c c'
            · right; right; exact ⟨Finset.mem_univ _, hmc, Or.inr ⟨by omega, hlt1⟩⟩
            · by_cases heq1 : dm = stepDist s c c'
              · right; right; exact ⟨Finset.mem_univ _, hmc, Or.inl heq1⟩
              · by_cases hlt2 : dm < stepDist s c τ
                · right; left; exact ⟨Finset.mem_univ _, hmc, Or.inr ⟨by omega, hlt2⟩⟩
                · by_cases heq2 : dm = stepDist s c τ
                  · right; left; exact ⟨Finset.mem_univ _, hmc, Or.inl heq2⟩
                  · left; exact ⟨Finset.mem_univ _, hmc, Or.inr (by omega)⟩
        rcases htot with h1 | h1 | h1
        · right; right
          have hmc' : m = c := by
            rw [← hm]
            exact orbitMin_eq_of_mem_orbitMins hr' hc_in_mins (mem_orbitSet.mp h1).symm
          rw [hmc']
          exact orbitMin_eq_of_mem_orbitMins hr (orbitMin_mem_orbitMins hr s τ) (Perm.SameCycle.refl s c)
        · right; left
          have hmeq : orbitMin hr' s' m = mτ' := (orbitMin_eq_iff hr').mpr (mem_orbitSet.mp h1).symm
          rw [← hm, hmeq]
        · left
          have hmeq : orbitMin hr' s' m = c' :=
            orbitMin_eq_of_mem_orbitMins hr' hc'_in_mins (mem_orbitSet.mp h1).symm
          rw [← hm, hmeq]
      · right; right
        have := (hother_min m hmc).1
        rw [← this, hm]
    · rintro (rfl | rfl | hm)
      · exact (mem_orbitMins_iff hr').mp hc'_in_mins
      · exact (mem_orbitMins_iff hr').mp (orbitMin_mem_orbitMins hr' s' τ)
      · by_cases hmc : s.SameCycle c m
        · have hmeq : m = c :=
            hm.symm.trans ((orbitMin_eq_iff hr).mpr (hmc.symm.trans (orbitMin_sameCycle hr s τ).symm))
          rw [hmeq]; exact (mem_orbitMins_iff hr').mp hc_in_mins
        · have := (hother_min m hmc).1
          rw [this, hm]
  have hmins_le_pa : ∀ m ∈ orbitMins hr s, (pos hr' m).val ≤ pa := by
    intro m hm
    by_cases hmc : m = c
    · rw [hmc, hc_pos']
    · have hlt_m : (pos hr m).val < pa := hord m hm hmc
      rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hmτ'_not_in : mτ' ∉ orbitMins hr s := fun hm => by
    have := hmins_le_pa mτ' hm
    omega
  have hc'_not_in : c' ∉ insert mτ' (orbitMins hr s) := fun hm => by
    rcases Finset.mem_insert.mp hm with hc'_eq | hm
    · have heq : (pos hr' c').val = (pos hr' mτ').val :=
        congrArg (fun z => (pos hr' z).val) hc'_eq
      omega
    · have := hmins_le_pa c' hm
      omega
  have hcard_s' : orbitCount s' = orbitCount s + 2 := by
    rw [orbitCount_eq_card_orbitMins hr', orbitCount_eq_card_orbitMins hr, hmins_eq,
      Finset.card_insert_of_notMem hc'_not_in, Finset.card_insert_of_notMem hmτ'_not_in]
  have hcard_le : orbitCount s' ≤ N := by
    rw [orbitCount_eq_card_orbitMins hr']
    simpa [Fintype.card_fin] using Finset.card_le_univ (orbitMins hr' s')
  have hpos_card : 0 < orbitCount s := by
    rw [orbitCount_eq_card_orbitMins hr]
    exact Finset.card_pos.mpr ⟨c, orbitMin_mem_orbitMins hr s τ⟩
  have hfwd_cond : fwdCond r s τ := ⟨⟨hr, hτ⟩, by rw [hfwd_eq, hcard_s']; omega⟩
  have hodd' : Odd (orbitCount s') := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by rw [hcard_s', hk]; ring⟩
  have hord' : ∀ m ∈ orbitMins hr' s', m ≠ mτ' → pos hr' m < pos hr' mτ' := by
    intro m hm hne_m
    rw [hmins_eq, Finset.mem_insert, Finset.mem_insert] at hm
    rcases hm with rfl | rfl | hm
    · exact hmτ'_gt
    · exact absurd rfl hne_m
    · have := hmins_le_pa m hm
      change (pos hr' m).val < (pos hr' mτ').val
      omega
  have hdrop' : τ = mτ' ∨ pos hr' τ < pos hr' (s'⁻¹ τ) := by
    have hne_cτ : c ≠ τ := hτ.symm
    have hne_c'τ : c' ≠ τ := fun e => by rw [e] at hτc'; exact lt_irrefl _ hτc'
    have hne_cc' : c ≠ c' := fun e => by rw [e] at hcτ_pos; exact lt_irrefl _ (lt_trans hcτ_pos hτc')
    have hs'inv : s'⁻¹ = cyc3 c c' τ * s⁻¹ := by
      dsimp only [s']; rw [_root_.mul_inv_rev, cyc3_inv hne_cτ hne_c'τ.symm hne_cc']
    by_cases hinv_c' : s⁻¹ τ = c'
    · left
      have hfix : s'⁻¹ τ = τ := by
        rw [hs'inv, Perm.mul_apply, hinv_c', cyc3_apply_b hne_c'τ hne_cτ]
      have hsτ : s' τ = τ := by
        have := congrArg s' hfix
        simpa using this.symm
      have horb_τ_1 : orbitSet s' τ = {τ} := by
        ext y
        simp only [mem_orbitSet, Finset.mem_singleton]
        exact ⟨fun h => (h.eq_of_left hsτ).symm, fun hy => by rw [hy]⟩
      have hm_in := orbitMin_mem_orbitSet hr' s' τ
      rw [horb_τ_1, Finset.mem_singleton] at hm_in
      exact hm_in.symm
    · right
      have hmem_S : s⁻¹ τ ∈ S := Finset.mem_filter.mpr ⟨inv_apply_mem_between hr hτ hlt, hlt⟩
      have hpc_lt : pc < (pos hr (s⁻¹ τ)).val := by
        have hle := pos_pickMinPos_le hr hS hmem_S
        change pc ≤ (pos hr (s⁻¹ τ)).val at hle
        have hne_pc : (pos hr (s⁻¹ τ)).val ≠ pc := fun e => hinv_c' ((pos hr).injective (Fin.ext e))
        omega
      have hnot_c : s⁻¹ τ ≠ c := fun e => by rw [e] at hpc_lt; omega
      have hnot_τ : s⁻¹ τ ≠ τ := fun e => by rw [e] at hpc_lt; omega
      have hsinv_eq : s'⁻¹ τ = s⁻¹ τ := by
        rw [hs'inv, Perm.mul_apply, cyc3_apply_other hnot_c hinv_c' hnot_τ]
      rw [hsinv_eq]
      change (pos hr' τ).val < (pos hr' (s⁻¹ τ)).val
      rw [hpos_val, hpos_val]; dsimp only [f]; rw [blockSwap_val, blockSwap_val]
      split_ifs <;> omega
  have hbwd_eq : bwdNext r' s' τ = (r, s) := by
    set S₁' := (orbitMins hr' s').erase mτ'
    have hS₁'_eq : S₁' = insert c' (orbitMins hr s) := by
      dsimp only [S₁']
      ext m
      simp only [hmins_eq, Finset.mem_erase, Finset.mem_insert]
      have hc'ne : c' ≠ mτ' := fun e => by rw [e] at hmτ'_gt; exact lt_irrefl _ hmτ'_gt
      constructor
      · rintro ⟨hmne, rfl | rfl | hm⟩
        · exact Or.inl rfl
        · exact absurd rfl hmne
        · exact Or.inr hm
      · rintro (rfl | hm)
        · exact ⟨hc'ne, Or.inl rfl⟩
        · exact ⟨fun e => hmτ'_not_in (e ▸ hm), Or.inr (Or.inr hm)⟩
    have h1' : S₁'.Nonempty := ⟨c', by rw [hS₁'_eq]; exact Finset.mem_insert_self _ _⟩
    have hc'_not_mins : c' ∉ orbitMins hr s := fun h => hc'_not_in (Finset.mem_insert_of_mem h)
    have hb_eq : pickMaxPos hr' S₁' h1' = c' := by
      refine pickMaxPos_eq hr' h1' (by rw [hS₁'_eq]; exact Finset.mem_insert_self _ _) ?_
      intro y hy
      rw [hS₁'_eq, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact le_rfl
      · change (pos hr' y).val ≤ (pos hr' c').val
        have := hmins_le_pa y hy
        omega
    set S₂' := S₁'.erase (pickMaxPos hr' S₁' h1')
    have hS₂'_eq : S₂' = orbitMins hr s := by
      dsimp only [S₂']
      rw [hb_eq, hS₁'_eq, Finset.erase_insert hc'_not_mins]
    have h2' : S₂'.Nonempty := ⟨c, by rw [hS₂'_eq]; exact orbitMin_mem_orbitMins hr s τ⟩
    have ha_eq : pickMaxPos hr' S₂' h2' = c := by
      refine pickMaxPos_eq hr' h2' (by rw [hS₂'_eq]; exact orbitMin_mem_orbitMins hr s τ) ?_
      intro y hy
      rw [hS₂'_eq] at hy
      change (pos hr' y).val ≤ (pos hr' c).val
      have := hmins_le_pa y hy
      omega
    rw [bwdNext_eq hr' h1' h2']
    have hcyc : cyc3 (pickMaxPos hr' S₂' h2') (pickMaxPos hr' S₁' h1') τ = cyc3 c c' τ :=
      cyc3_eq ha_eq hb_eq rfl
    have hne_cτ : c ≠ τ := hτ.symm
    have hne_c'τ : c' ≠ τ := fun e => by rw [e] at hτc'; exact lt_irrefl _ hτc'
    have hne_cc' : c ≠ c' := fun e => by rw [e] at hcτ_pos; exact lt_irrefl _ (lt_trans hcτ_pos hτc')
    have hinv_c : cyc3 c τ c' * cyc3 c c' τ = 1 := by
      rw [← cyc3_inv hne_cτ hne_c'τ.symm hne_cc']
      exact mul_inv_cancel _
    ext1 <;> dsimp only [r', s'] <;> rw [hcyc, mul_assoc, hinv_c, mul_one]
  have hbwd_cond : bwdCond r' s' τ := by
    refine ⟨hr', by omega, ?_⟩
    rw [hbwd_eq]
    change orbitCount s < orbitCount s'
    omega
  rw [hfwd_eq]
  exact ⟨hfwd_cond, ⟨hr', hN, hodd', hτ0, hord', hdrop'⟩, hbwd_cond, hbwd_eq⟩

private lemma bwdStep_spec {N : ℕ} [NeZero N] {r s : Perm (Fin N)} {τ : Fin N}
    (h : BwdInv r s τ) (hgt : 1 < orbitCount s) :
    bwdCond r s τ ∧
      BwdInv (bwdNext r s τ).1 (bwdNext r s τ).2 τ ∧
      fwdCond (bwdNext r s τ).1 (bwdNext r s τ).2 τ ∧
      fwdNext (bwdNext r s τ).1 (bwdNext r s τ).2 τ = (r, s) := by
  rcases h with ⟨hr, hN, hodd, hτ0, hord, hdrop⟩
  have h3 : 3 ≤ orbitCount s := by
    obtain ⟨k, hk⟩ := hodd
    omega
  set mτ := orbitMin hr s τ
  set S₁ := (orbitMins hr s).erase mτ
  have hmτ_in : mτ ∈ orbitMins hr s := orbitMin_mem_orbitMins hr s τ
  have hcard_S₁ : 2 ≤ S₁.card := by
    dsimp only [S₁]
    rw [Finset.card_erase_of_mem hmτ_in, ← orbitCount_eq_card_orbitMins hr]
    omega
  have h1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  set b := pickMaxPos hr S₁ h1
  have hb_mem : b ∈ S₁ := pickMaxPos_mem hr h1
  set S₂ := S₁.erase b
  have hcard_S₂ : 1 ≤ S₂.card := by
    dsimp only [S₂]
    rw [Finset.card_erase_of_mem hb_mem]
    omega
  have h2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  set a := pickMaxPos hr S₂ h2
  have ha_mem : a ∈ S₂ := pickMaxPos_mem hr h2
  have ha_S₁ : a ∈ S₁ := Finset.mem_of_mem_erase ha_mem
  have ha_ne_b : a ≠ b := Finset.ne_of_mem_erase ha_mem
  have ha_mins : a ∈ orbitMins hr s := Finset.mem_of_mem_erase ha_S₁
  have ha_ne_mτ : a ≠ mτ := Finset.ne_of_mem_erase ha_S₁
  have hb_mins : b ∈ orbitMins hr s := Finset.mem_of_mem_erase hb_mem
  have hb_ne_mτ : b ≠ mτ := Finset.ne_of_mem_erase hb_mem
  have hab_pos : pos hr a < pos hr b :=
    lt_of_le_of_ne (le_pos_pickMaxPos hr h1 ha_S₁) (fun e => ha_ne_b ((pos hr).injective e))
  have hbm_pos : pos hr b < pos hr mτ := hord b hb_mins hb_ne_mτ
  have hmτ_pos : pos hr mτ ≤ pos hr τ := pos_orbitMin_le hr (Perm.SameCycle.refl s τ)
  have hbτ_pos : pos hr b < pos hr τ := lt_of_lt_of_le hbm_pos hmτ_pos
  have haτ_pos : pos hr a < pos hr τ := lt_trans hab_pos hbτ_pos
  have hab_sc : ¬ s.SameCycle a b := fun h =>
    ha_ne_b (by rw [← orbitMin_eq_of_mem_orbitMins hr ha_mins (Perm.SameCycle.refl s a),
      orbitMin_eq_of_mem_orbitMins hr hb_mins h])
  have hbc_sc : ¬ s.SameCycle b τ := fun h =>
    hb_ne_mτ (orbitMin_eq_of_mem_orbitMins hr hb_mins h.symm |>.symm)
  have hac_sc : ¬ s.SameCycle a τ := fun h =>
    ha_ne_mτ (orbitMin_eq_of_mem_orbitMins hr ha_mins h.symm |>.symm)
  set pa := (pos hr a).val
  set pb := (pos hr b).val
  set pc := (pos hr τ).val
  have hpab : pa < pb := hab_pos
  have hpbc : pb < pc := hbτ_pos
  have hpcN : pc < N := (pos hr τ).isLt
  set hb : pa < pb ∧ pb < pc ∧ pc < N := ⟨hpab, hpbc, hpcN⟩
  set f := blockSwap pa pb pc hb
  obtain ⟨hr', hpos'⟩ := blockSwap_pos_eq hN hr hab_pos hbτ_pos
  set r' := r * cyc3 a b τ
  set s' := s * cyc3 a b τ
  have hbwd_eq : bwdNext r s τ = (r', s') := bwdNext_eq hr h1 h2
  have hpos_val : ∀ z, (pos hr' z).val = (f (pos hr z)).val := fun z => by
    rw [hpos', Perm.mul_apply]
  obtain ⟨horb_a, hbet_a, horb_other⟩ := sameCycle_merge s hab_sc hbc_sc hac_sc
  have ha_pos' : (pos hr' a).val = pa := by
    rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have ha_in_mins' : a ∈ orbitMins hr' s' := by
    simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
    intro y hy
    have hy' : y ∈ orbitSet s' a := mem_orbitSet.mpr hy
    rw [horb_a, Finset.mem_union, Finset.mem_union] at hy'
    change (pos hr' a).val ≤ (pos hr' y).val
    rw [ha_pos']
    have hle_y : pa ≤ (pos hr y).val := by
      rcases hy' with (hy_a | hy_b) | hy_τ
      · have := pos_orbitMin_le hr (mem_orbitSet.mp hy_a)
        rw [(mem_orbitMins_iff hr).mp ha_mins] at this
        exact this
      · have := pos_orbitMin_le hr (mem_orbitSet.mp hy_b)
        rw [(mem_orbitMins_iff hr).mp hb_mins] at this
        change pb ≤ (pos hr y).val at this
        omega
      · have := pos_orbitMin_le hr (mem_orbitSet.mp hy_τ)
        exact le_trans (le_of_lt (lt_trans hpab hbm_pos)) this
    rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have ha_min_τ : orbitMin hr' s' τ = a := by
    refine orbitMin_eq_of_mem_orbitMins hr' ha_in_mins' ?_
    have hy_mem : τ ∈ orbitSet s' a := by
      rw [horb_a, Finset.mem_union]
      exact Or.inr (orbitSet_self s τ)
    exact (mem_orbitSet.mp hy_mem).symm
  have ha_min_b : orbitMin hr' s' b = a := by
    refine orbitMin_eq_of_mem_orbitMins hr' ha_in_mins' ?_
    have hy_mem : b ∈ orbitSet s' a := by
      rw [horb_a, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inr (orbitSet_self s b))
    exact (mem_orbitSet.mp hy_mem).symm
  have hother_min : ∀ x, ¬ s.SameCycle a x → ¬ s.SameCycle b x → ¬ s.SameCycle τ x →
      orbitMin hr' s' x = orbitMin hr s x ∧ (pos hr' (orbitMin hr s x)).val < pa := by
    intro x hnax hnbx hnτx
    set mx := orbitMin hr s x
    have hne_a : mx ≠ a := fun e => hnax (e ▸ (orbitMin_sameCycle hr s x).symm)
    have hne_b : mx ≠ b := fun e => hnbx (e ▸ (orbitMin_sameCycle hr s x).symm)
    have hne_mτ : mx ≠ mτ := fun e => hnτx ((orbitMin_sameCycle hr s τ).trans
      (show s.SameCycle mτ x from e ▸ (orbitMin_sameCycle hr s x).symm))
    have hmx_S₂ : mx ∈ S₂ := Finset.mem_erase.mpr ⟨hne_b, Finset.mem_erase.mpr ⟨hne_mτ, orbitMin_mem_orbitMins hr s x⟩⟩
    have hmx_lt : (pos hr mx).val < pa := lt_of_le_of_ne (le_pos_pickMaxPos hr h2 hmx_S₂) (fun e => hne_a ((pos hr).injective (Fin.ext e)))
    have hhorb := horb_other x hnax hnbx hnτx
    have hxs_set : mx ∈ orbitSet s' x := by
      rw [hhorb]
      exact mem_orbitSet.mpr (orbitMin_sameCycle hr s x)
    have hmx_in : mx ∈ orbitMins hr' s' := by
      simp only [orbitMins, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      have hy_s' : s'.SameCycle x y := (mem_orbitSet.mp hxs_set).trans hy
      have hy_s : s.SameCycle x y := by
        have : y ∈ orbitSet s x := by rw [← hhorb]; exact mem_orbitSet.mpr hy_s'
        exact mem_orbitSet.mp this
      have hle : (pos hr mx).val ≤ (pos hr y).val := pos_orbitMin_le hr hy_s
      change (pos hr' mx).val ≤ (pos hr' y).val
      rw [hpos_val, hpos_val]; dsimp only [f]; rw [blockSwap_val, blockSwap_val]
      split_ifs <;> omega
    have hpos_mx : (pos hr' mx).val = (pos hr mx).val := by
      rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
    exact ⟨orbitMin_eq_of_mem_orbitMins hr' hmx_in (mem_orbitSet.mp hxs_set), hpos_mx ▸ hmx_lt⟩
  have hmins_eq : orbitMins hr' s' = S₂ := by
    ext m
    rw [mem_orbitMins_iff hr']
    constructor
    · intro hm
      by_cases htot : s.SameCycle a m ∨ s.SameCycle b m ∨ s.SameCycle τ m
      · have hsm : s'.SameCycle a m := by
          apply mem_orbitSet.mp
          rw [horb_a, Finset.mem_union, Finset.mem_union]
          simp only [mem_orbitSet]
          rcases htot with h1 | h1 | h1
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
        have := orbitMin_eq_of_mem_orbitMins hr' ha_in_mins' hsm.symm
        rw [← hm, this]
        exact ha_mem
      · push Not at htot
        obtain ⟨h1m, _⟩ := hother_min m htot.1 htot.2.1 htot.2.2
        have hm_mins : m ∈ orbitMins hr s := (mem_orbitMins_iff hr).mpr (by rw [← h1m, hm])
        have hne_mτ : m ≠ mτ := fun e => htot.2.2 (by rw [e]; exact orbitMin_sameCycle hr s τ)
        have hne_b : m ≠ b := fun e => htot.2.1 (e ▸ Perm.SameCycle.refl s b)
        exact Finset.mem_erase.mpr ⟨hne_b, Finset.mem_erase.mpr ⟨hne_mτ, hm_mins⟩⟩
    · intro hm
      by_cases hma : m = a
      · rw [hma]; exact (mem_orbitMins_iff hr').mp ha_in_mins'
      · have hm_S₁ : m ∈ S₁ := Finset.mem_of_mem_erase hm
        have hm_mins : m ∈ orbitMins hr s := Finset.mem_of_mem_erase hm_S₁
        have hm_b : m ≠ b := Finset.ne_of_mem_erase hm
        have hm_mτ : m ≠ mτ := Finset.ne_of_mem_erase hm_S₁
        have hna : ¬ s.SameCycle a m := fun h => hma (by
          rw [← orbitMin_eq_of_mem_orbitMins hr hm_mins h, (mem_orbitMins_iff hr).mp ha_mins])
        have hnb : ¬ s.SameCycle b m := fun h => hm_b (by
          rw [← orbitMin_eq_of_mem_orbitMins hr hm_mins h, (mem_orbitMins_iff hr).mp hb_mins])
        have hnτ : ¬ s.SameCycle τ m := fun h => hm_mτ (by
          rw [← orbitMin_eq_of_mem_orbitMins hr hm_mins h])
        rw [(hother_min m hna hnb hnτ).1]
        exact (mem_orbitMins_iff hr).mp hm_mins
  have hcard_s' : orbitCount s' = orbitCount s - 2 := by
    rw [orbitCount_eq_card_orbitMins hr', orbitCount_eq_card_orbitMins hr, hmins_eq]
    dsimp only [S₂, S₁]
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem hmτ_in]
    omega
  have hbwd_cond : bwdCond r s τ := ⟨hr, hgt, by rw [hbwd_eq, hcard_s']; omega⟩
  have hodd' : Odd (orbitCount s') := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by rw [hcard_s', hk]; omega⟩
  have hord' : ∀ m ∈ orbitMins hr' s', m ≠ a → pos hr' m < pos hr' a := by
    intro m hm hne_a
    rw [hmins_eq] at hm
    have hm_lt : (pos hr m).val < pa := lt_of_le_of_ne (le_pos_pickMaxPos hr h2 hm)
      (fun e => hne_a ((pos hr).injective (Fin.ext e)))
    change (pos hr' m).val < (pos hr' a).val
    rw [ha_pos', hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hτ_pos' : (pos hr' τ).val = pa + (pc - pb) := by
    rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hb_pos' : (pos hr' b).val = pc := by
    rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hdrop' : pos hr' τ < pos hr' (s'⁻¹ τ) := by
    have hne_ab : a ≠ b := ha_ne_b
    have hne_bτ : b ≠ τ := fun e => hbc_sc (e ▸ Perm.SameCycle.refl s b)
    have hne_aτ : a ≠ τ := fun e => hac_sc (e ▸ Perm.SameCycle.refl s a)
    have hs'inv : s'⁻¹ = cyc3 a τ b * s⁻¹ := by
      dsimp only [s']; rw [_root_.mul_inv_rev, cyc3_inv hne_ab hne_bτ hne_aτ]
    change (pos hr' τ).val < (pos hr' (s'⁻¹ τ)).val
    rw [hτ_pos']
    rcases hdrop with ⟨hsτ_fix, _⟩ | hlt
    · rw [hs'inv, Perm.mul_apply, hsτ_fix, cyc3_apply_b hne_bτ.symm hne_ab, hb_pos']
      omega
    · have hpc_lt : pc < (pos hr (s⁻¹ τ)).val := hlt
      have hna : s⁻¹ τ ≠ a := fun e => by rw [e] at hpc_lt; omega
      have hnb : s⁻¹ τ ≠ b := fun e => by rw [e] at hpc_lt; omega
      have hnτ : s⁻¹ τ ≠ τ := fun e => by rw [e] at hpc_lt; omega
      rw [hs'inv, Perm.mul_apply, cyc3_apply_other hna hnτ hnb, hpos_val]
      dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
  have hfwd_eq : fwdNext r' s' τ = (r, s) := by
    have hτ_ne_a : τ ≠ a := fun e => hac_sc (e ▸ Perm.SameCycle.refl s τ)
    have hτ_ne_min : τ ≠ orbitMin hr' s' τ := by rw [ha_min_τ]; exact hτ_ne_a
    set S' := (betweenCycle s' (orbitMin hr' s' τ) τ).filter (fun u => pos hr' τ < pos hr' u)
    have hb_in_bet : b ∈ betweenCycle s' (orbitMin hr' s' τ) τ := by
      rw [ha_min_τ, hbet_a, Finset.mem_union]
      exact Or.inl (orbitSet_self s b)
    have hb_gt_τ : pos hr' τ < pos hr' b := by
      change (pos hr' τ).val < (pos hr' b).val; rw [hτ_pos', hb_pos']; omega
    have hS' : S'.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb_in_bet, hb_gt_τ⟩⟩
    have hc'_eq : pickMinPos hr' S' hS' = b := by
      refine pickMinPos_eq hr' hS' (Finset.mem_filter.mpr ⟨hb_in_bet, hb_gt_τ⟩) ?_
      intro u hu
      obtain ⟨hu_bet, hu_gt⟩ := Finset.mem_filter.mp hu
      rw [ha_min_τ, hbet_a, Finset.mem_union, Finset.mem_erase] at hu_bet
      change (pos hr' b).val ≤ (pos hr' u).val
      rw [hb_pos']
      change (pos hr' τ).val < (pos hr' u).val at hu_gt
      rw [hτ_pos'] at hu_gt
      have hu_gt_pb : pb ≤ (pos hr u).val := by
        rcases hu_bet with hub | ⟨_, huτ⟩
        · have := pos_orbitMin_le hr (mem_orbitSet.mp hub)
          rw [(mem_orbitMins_iff hr).mp hb_mins] at this
          exact this
        · have := pos_orbitMin_le hr (mem_orbitSet.mp huτ)
          exact le_trans (le_of_lt hbm_pos) this
      have h_or : (pos hr u).val = pb ∨ pc < (pos hr u).val := by
        rw [hpos_val] at hu_gt; dsimp only [f] at hu_gt; rw [blockSwap_val] at hu_gt
        by_contra hcon
        by_cases hle_pc : (pos hr u).val ≤ pc
        · split_ifs at hu_gt <;> omega
        · omega
      rcases h_or with heq | hgt_pc
      · rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
      · rw [hpos_val]; dsimp only [f]; rw [blockSwap_val]; split_ifs <;> omega
    have hcyc : cyc3 (orbitMin hr' s' τ) τ (pickMinPos hr' S' hS') = cyc3 a τ b :=
      cyc3_eq ha_min_τ rfl hc'_eq
    dsimp only [S'] at hcyc
    rw [fwdNext_eq hr' hτ_ne_min hS']
    have hne_ab : a ≠ b := ha_ne_b
    have hne_bτ : b ≠ τ := fun e => hbc_sc (e ▸ Perm.SameCycle.refl s b)
    have hne_aτ : a ≠ τ := fun e => hac_sc (e ▸ Perm.SameCycle.refl s a)
    have hinv_a : cyc3 a b τ * cyc3 a τ b = 1 := by
      rw [← cyc3_inv hne_ab hne_bτ hne_aτ]
      exact mul_inv_cancel _
    ext1 <;> dsimp only [r', s'] <;> rw [hcyc, mul_assoc, hinv_a, mul_one]
  have hfwd_cond : fwdCond r' s' τ := by
    refine ⟨⟨hr', ?_⟩, ?_⟩
    · rw [ha_min_τ]; exact fun e => hac_sc (e ▸ Perm.SameCycle.refl s τ)
    · rw [hfwd_eq, hcard_s']
      have hleN : orbitCount s ≤ N := by
        rw [orbitCount_eq_card_orbitMins hr]
        simpa [Fintype.card_fin] using Finset.card_le_univ (orbitMins hr s)
      change N - orbitCount s < N - (orbitCount s - 2)
      omega
  rw [hbwd_eq]
  refine ⟨hbwd_cond, ⟨hr', hN, hodd', hτ0, ?_, Or.inr hdrop'⟩, hfwd_cond, hfwd_eq⟩
  intro m hm hne_m
  change m ∈ orbitMins hr' s' at hm
  change m ≠ orbitMin hr' s' τ at hne_m
  change pos hr' m < pos hr' (orbitMin hr' s' τ)
  rw [ha_min_τ] at hne_m ⊢
  exact hord' m hm hne_m

private lemma fwdLoop_inv {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) (h : FwdInv r s τ) :
    FwdInv (fwdLoop r s τ).1 (fwdLoop r s τ).2 τ ∧
      (∀ hr : FullCycle (fwdLoop r s τ).1,
        τ = orbitMin hr (fwdLoop r s τ).2 τ) := by
  rw [fwdLoop]
  by_cases hτ : ∀ hr : FullCycle r, τ = orbitMin hr s τ
  · have hnc : ¬ fwdCond r s τ := fun hc => by
      obtain ⟨hr, hne⟩ := hc.1
      exact hne (hτ hr)
    rw [dif_neg hnc]
    exact ⟨h, hτ⟩
  · push Not at hτ
    have hτ' : ∀ hr : FullCycle r, τ ≠ orbitMin hr s τ := fun hr => by
      obtain ⟨hr0, hne0⟩ := hτ
      have : hr = hr0 := Subsingleton.elim _ _
      subst this; exact hne0
    obtain ⟨hc, hinv', _, _⟩ := fwdStep_spec h hτ'
    rw [dif_pos hc]
    exact fwdLoop_inv (fwdNext r s τ).1 (fwdNext r s τ).2 τ hinv'
termination_by N - orbitCount s
decreasing_by exact hc.2

private lemma bwdLoop_inv {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N) (h : BwdInv r s τ) :
    BwdInv (bwdLoop r s τ).1 (bwdLoop r s τ).2 τ ∧
      orbitCount (bwdLoop r s τ).2 = 1 := by
  rw [bwdLoop]
  by_cases h1 : orbitCount s = 1
  · have hnc : ¬ bwdCond r s τ := fun hc => by have := hc.2.1; omega
    rw [dif_neg hnc]
    exact ⟨h, h1⟩
  · have hgt : 1 < orbitCount s := by
      rcases h with ⟨hr, _, _, _, _, _⟩
      have hpos : 0 < orbitCount s := by
        rw [orbitCount_eq_card_orbitMins hr]
        exact Finset.card_pos.mpr ⟨orbitMin hr s τ, orbitMin_mem_orbitMins hr s τ⟩
      omega
    obtain ⟨hc, hinv', _, _⟩ := bwdStep_spec h hgt
    rw [dif_pos hc]
    exact bwdLoop_inv (bwdNext r s τ).1 (bwdNext r s τ).2 τ hinv'
termination_by orbitCount s
decreasing_by exact hc.2.2

private lemma bwdLoop_fwdLoop {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N)
    (h : FwdInv r s τ) :
    bwdLoop (fwdLoop r s τ).1 (fwdLoop r s τ).2 τ = bwdLoop r s τ := by
  rw [fwdLoop]
  by_cases hc : fwdCond r s τ
  · have hτ' : ∀ hr : FullCycle r, τ ≠ orbitMin hr s τ := fun hr => by
      obtain ⟨hr0, hne0⟩ := hc.1
      have : hr = hr0 := Subsingleton.elim _ _
      subst this; exact hne0
    obtain ⟨_, hinv', hbc, hbe⟩ := fwdStep_spec h hτ'
    rw [dif_pos hc]
    have ih := bwdLoop_fwdLoop (fwdNext r s τ).1 (fwdNext r s τ).2 τ hinv'
    rw [ih]
    conv_lhs => rw [bwdLoop, dif_pos hbc, hbe]
  · rw [dif_neg hc]
termination_by N - orbitCount s
decreasing_by exact hc.2

private lemma fwdLoop_bwdLoop {N : ℕ} [NeZero N] (r s : Perm (Fin N)) (τ : Fin N)
    (h : BwdInv r s τ) :
    fwdLoop (bwdLoop r s τ).1 (bwdLoop r s τ).2 τ = fwdLoop r s τ := by
  rw [bwdLoop]
  by_cases hc : bwdCond r s τ
  · have hgt : 1 < orbitCount s := hc.2.1
    obtain ⟨_, hinv', hfc, hfe⟩ := bwdStep_spec h hgt
    rw [dif_pos hc]
    have ih := fwdLoop_bwdLoop (bwdNext r s τ).1 (bwdNext r s τ).2 τ hinv'
    rw [ih]
    conv_lhs => rw [fwdLoop, dif_pos hfc, hfe]
  · rw [dif_neg hc]
termination_by orbitCount s
decreasing_by exact hc.2.2

end ClassicalChapuy

/-! ### Part 5: Chapuy bijection and exact enumeration -/

section ClassicalEnum
open Classical

private lemma fwdNext_mul {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (fwdNext r s τ).2 = α * (fwdNext r s τ).1 := by
  dsimp only [fwdNext]
  by_cases hr : FullCycle r
  · rw [dif_pos hr]
    by_cases hτ : τ ≠ orbitMin hr s τ
    · rw [dif_pos hτ]
      by_cases hS : ((betweenCycle s (orbitMin hr s τ) τ).filter
          (fun u => pos hr τ < pos hr u)).Nonempty
      · rw [dif_pos hS]; simp [hs, mul_assoc]
      · rw [dif_neg hS]; exact hs
    · rw [dif_neg hτ]; exact hs
  · rw [dif_neg hr]; exact hs

private lemma fwdLoop_mul {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (fwdLoop r s τ).2 = α * (fwdLoop r s τ).1 := by
  rw [fwdLoop]
  by_cases h : fwdCond r s τ
  · rw [dif_pos h]
    exact fwdLoop_mul α (fwdNext r s τ).1 (fwdNext r s τ).2 τ (fwdNext_mul α r s τ hs)
  · rw [dif_neg h]; exact hs
termination_by N - orbitCount s
decreasing_by exact h.2

private lemma bwdNext_mul {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (bwdNext r s τ).2 = α * (bwdNext r s τ).1 := by
  dsimp only [bwdNext]
  by_cases hr : FullCycle r
  · rw [dif_pos hr]
    by_cases h1 : ((orbitMins hr s).erase (orbitMin hr s τ)).Nonempty
    · rw [dif_pos h1]
      by_cases h2 : (((orbitMins hr s).erase (orbitMin hr s τ)).erase
          (pickMaxPos hr ((orbitMins hr s).erase (orbitMin hr s τ)) h1)).Nonempty
      · rw [dif_pos h2]; simp [hs, mul_assoc]
      · rw [dif_neg h2]; exact hs
    · rw [dif_neg h1]; exact hs
  · rw [dif_neg hr]; exact hs

private lemma bwdLoop_mul {N : ℕ} [NeZero N] (α r s : Perm (Fin N)) (τ : Fin N)
    (hs : s = α * r) : (bwdLoop r s τ).2 = α * (bwdLoop r s τ).1 := by
  rw [bwdLoop]
  by_cases h : bwdCond r s τ
  · rw [dif_pos h]
    exact bwdLoop_mul α (bwdNext r s τ).1 (bwdNext r s τ).2 τ (bwdNext_mul α r s τ hs)
  · rw [dif_neg h]; exact hs
termination_by orbitCount s
decreasing_by exact h.2.2

def MapPair (g : ℕ) : Type :=
  Σ α : MapInvol g, { τ : Fin (4 * (g + 1)) // τ ∈ drops α.1 }

def NonMapFPF (g : ℕ) : Type :=
  { α : FPFInvol (4 * (g + 1)) // ¬ FullCycle (α.1 * finRotate (4 * (g + 1))) }

private lemma mapPair_ext {g : ℕ} {p₁ p₂ : MapPair g}
    (h1 : p₁.1 = p₂.1) (h2 : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨a₁, ⟨t₁, ht₁⟩⟩
  rcases p₂ with ⟨a₂, ⟨t₂, ht₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2
  rfl

private lemma mapInvol_fwdInv (g : ℕ) (p : MapPair g) :
    FwdInv (finRotate (4 * (g + 1))) (p.1.1 * finRotate (4 * (g + 1))) p.2.1 := by
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  set hr₀ := fullCycle_finRotate (4 * (g + 1)) hN
  set s₀ := p.1.1 * finRotate (4 * (g + 1))
  have hs₀_full : FullCycle s₀ := ⟨p.1.2.2.2.1, p.1.2.2.2.2⟩
  have hcnt1 : orbitCount s₀ = 1 := (orbitCount_eq_one_iff hN s₀).mpr hs₀_full
  have hcard1 : (orbitMins hr₀ s₀).card = 1 := by
    rw [← orbitCount_eq_card_orbitMins hr₀, hcnt1]
  have hmem := Finset.mem_filter.mp p.2.2
  refine ⟨hr₀, hN, ?_, hmem.2.1, ?_, Or.inr ?_⟩
  · rw [hcnt1]; exact odd_one
  · intro m hm hm_ne
    exfalso
    have hsub : {m, orbitMin hr₀ s₀ p.2.1} ⊆ orbitMins hr₀ s₀ :=
      Finset.insert_subset_iff.mpr ⟨hm, Finset.singleton_subset_iff.mpr
        (orbitMin_mem_orbitMins hr₀ s₀ p.2.1)⟩
    have h2 : 2 ≤ (orbitMins hr₀ s₀).card := by
      simpa [Finset.card_pair hm_ne] using Finset.card_le_card hsub
    omega
  · rw [pos_finRotate hN, Perm.one_apply, Perm.one_apply]
    exact hmem.2.2

private noncomputable def chapuyFwd (g : ℕ) (p : MapPair g) : NonMapFPF g :=
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  let r₀ := finRotate (4 * (g + 1))
  let s₀ := p.1.1 * r₀
  let hloop := fwdLoop_inv r₀ s₀ p.2.1 (mapInvol_fwdInv g p)
  let hr_f : FullCycle (fwdLoop r₀ s₀ p.2.1).1 := hloop.1.choose
  let q := pos hr_f
  let α_out : Perm (Fin (4 * (g + 1))) := q * p.1.1 * q⁻¹
  have hinv_α : α_out * α_out = 1 := by
    dsimp only [α_out]
    calc (q * p.1.1 * q⁻¹) * (q * p.1.1 * q⁻¹)
        = q * (p.1.1 * p.1.1) * q⁻¹ := by group
      _ = q * 1 * q⁻¹ := by rw [p.1.2.1]
      _ = 1 := by group
  have hfpf_α : ∀ x, α_out x ≠ x := fun x => by
    obtain ⟨w, rfl⟩ : ∃ w, q w = x := ⟨q⁻¹ x, by simp⟩
    dsimp only [α_out]
    rw [Perm.mul_apply, Perm.mul_apply, show q⁻¹ (q w) = w by simp, q.injective.ne_iff]
    exact p.1.2.2.1 w
  have hsf : (fwdLoop r₀ s₀ p.2.1).2 = p.1.1 * (fwdLoop r₀ s₀ p.2.1).1 :=
    fwdLoop_mul p.1.1 r₀ s₀ p.2.1 rfl
  have hconj_s : α_out * r₀ = q * (fwdLoop r₀ s₀ p.2.1).2 * q⁻¹ := by
    dsimp only [α_out, q]
    calc (pos hr_f * p.1.1 * (pos hr_f)⁻¹) * r₀
        = (pos hr_f * p.1.1 * (pos hr_f)⁻¹) * (pos hr_f * (fwdLoop r₀ s₀ p.2.1).1 * (pos hr_f)⁻¹) := by
          congr 1; exact (pos_conj hr_f).symm
      _ = pos hr_f * (p.1.1 * (fwdLoop r₀ s₀ p.2.1).1) * (pos hr_f)⁻¹ := by group
      _ = pos hr_f * (fwdLoop r₀ s₀ p.2.1).2 * (pos hr_f)⁻¹ := by rw [← hsf]
  have hτ0 : p.2.1 ≠ 0 := hloop.1.choose_spec.2.2.1
  have hτ_min : p.2.1 = orbitMin hr_f (fwdLoop r₀ s₀ p.2.1).2 p.2.1 := hloop.2 hr_f
  have h0_min : orbitMin hr_f (fwdLoop r₀ s₀ p.2.1).2 0 = 0 := by
    apply (pos hr_f).injective
    apply Fin.ext
    have hle : (pos hr_f (orbitMin hr_f (fwdLoop r₀ s₀ p.2.1).2 0)).val ≤ (pos hr_f 0).val :=
      pos_orbitMin_le hr_f (Perm.SameCycle.refl _ 0)
    rw [pos_zero hr_f, Fin.val_zero] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  have h0_in : (0 : Fin (4 * (g + 1))) ∈ orbitMins hr_f (fwdLoop r₀ s₀ p.2.1).2 := by
    rw [mem_orbitMins_iff hr_f]; exact h0_min
  have hτ_in : p.2.1 ∈ orbitMins hr_f (fwdLoop r₀ s₀ p.2.1).2 := by
    rw [mem_orbitMins_iff hr_f]; exact hτ_min.symm
  have h2_card : 2 ≤ (orbitMins hr_f (fwdLoop r₀ s₀ p.2.1).2).card := by
    have hsub : {p.2.1, (0 : Fin (4 * (g + 1)))} ⊆ orbitMins hr_f (fwdLoop r₀ s₀ p.2.1).2 :=
      Finset.insert_subset_iff.mpr ⟨hτ_in, Finset.singleton_subset_iff.mpr h0_in⟩
    simpa [Finset.card_pair hτ0] using Finset.card_le_card hsub
  have hcnt_sf : 2 ≤ orbitCount (fwdLoop r₀ s₀ p.2.1).2 := by
    rw [orbitCount_eq_card_orbitMins hr_f]; exact h2_card
  have hnon : ¬ FullCycle (α_out * r₀) := by
    have hp_r : FullCycle (q * (fwdLoop r₀ s₀ p.2.1).1 * q⁻¹) := by
      rw [pos_conj hr_f]; exact fullCycle_finRotate (4 * (g + 1)) hN
    intro hfull
    have hcnt1 : orbitCount (α_out * r₀) = 1 := (orbitCount_eq_one_iff hN _).mpr hfull
    rw [hconj_s, orbitCount_conj hr_f hp_r (pos_zero hr_f)] at hcnt1
    omega
  ⟨⟨α_out, hinv_α, hfpf_α⟩, hnon⟩

private lemma nonMap_bwdInv (g : ℕ) (α : NonMapFPF g) :
    have : NeZero (4 * (g + 1)) := ⟨by omega⟩
    let hr₀ := fullCycle_finRotate (4 * (g + 1)) (by omega)
    let s₀ := α.1.1 * finRotate (4 * (g + 1))
    let S₀ := orbitMins hr₀ s₀
    ∃ hS₀ : S₀.Nonempty,
      BwdInv (finRotate (4 * (g + 1))) s₀ (pickMaxPos hr₀ S₀ hS₀) := by
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  set hr₀ := fullCycle_finRotate (4 * (g + 1)) hN
  set s₀ := α.1.1 * finRotate (4 * (g + 1))
  set S₀ := orbitMins hr₀ s₀
  have hodd : Odd (orbitCount s₀) := orbitCount_odd g α.1 (finRotate (4 * (g + 1))) hr₀
  have hne1 : orbitCount s₀ ≠ 1 := fun h1 => α.2 ((orbitCount_eq_one_iff hN s₀).mp h1)
  have h3 : 3 ≤ S₀.card := by
    rw [← orbitCount_eq_card_orbitMins hr₀]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hS₀, ?_⟩
  set τ₀ := pickMaxPos hr₀ S₀ hS₀
  have hτ₀_in : τ₀ ∈ S₀ := pickMaxPos_mem hr₀ hS₀
  have hτ₀_min : orbitMin hr₀ s₀ τ₀ = τ₀ := (mem_orbitMins_iff hr₀).mp hτ₀_in
  have h0_in : (0 : Fin (4 * (g + 1))) ∈ S₀ := by
    rw [mem_orbitMins_iff hr₀]
    apply (pos hr₀).injective
    apply Fin.ext
    have hle : (pos hr₀ (orbitMin hr₀ s₀ 0)).val ≤ (pos hr₀ 0).val :=
      pos_orbitMin_le hr₀ (Perm.SameCycle.refl _ 0)
    rw [pos_zero hr₀, Fin.val_zero] at hle ⊢
    exact Nat.eq_zero_of_le_zero hle
  have hτ₀_ne0 : τ₀ ≠ 0 := by
    have hcard_er : 2 ≤ (S₀.erase 0).card := by
      rw [Finset.card_erase_of_mem h0_in]; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (S₀.erase 0).card)
    have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
    have hmS : m ∈ S₀ := Finset.mem_of_mem_erase hm
    have hm_pos : pos hr₀ 0 < pos hr₀ m := by
      rw [pos_zero hr₀]
      exact Fin.pos_of_ne_zero (fun e => hm0 ((pos hr₀).injective (by rw [e, pos_zero hr₀])))
    have hle := le_pos_pickMaxPos hr₀ hS₀ hmS
    have hlt : pos hr₀ 0 < pos hr₀ τ₀ := lt_of_lt_of_le hm_pos hle
    exact fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  refine ⟨hr₀, hN, hodd, hτ₀_ne0, ?_, ?_⟩
  · intro m hm hm_ne
    rw [hτ₀_min] at hm_ne ⊢
    exact lt_of_le_of_ne (le_pos_pickMaxPos hr₀ hS₀ hm) (fun e => hm_ne ((pos hr₀).injective e))
  · by_cases hfix : s₀⁻¹ τ₀ = τ₀
    · exact Or.inl ⟨hfix, hτ₀_min.symm⟩
    · right
      have hsc : s₀.SameCycle τ₀ (s₀⁻¹ τ₀) :=
        Perm.sameCycle_symm_apply_right.mpr (Perm.SameCycle.refl s₀ τ₀)
      have hle : pos hr₀ τ₀ ≤ pos hr₀ (s₀⁻¹ τ₀) := by
        conv_lhs => rw [← hτ₀_min]
        exact pos_orbitMin_le hr₀ hsc
      exact lt_of_le_of_ne hle (fun e => hfix ((pos hr₀).injective e).symm)

private noncomputable def chapuyBwd (g : ℕ) (α : NonMapFPF g) : MapPair g :=
  have : NeZero (4 * (g + 1)) := ⟨by omega⟩
  have hN : 2 ≤ 4 * (g + 1) := by omega
  let r₀ := finRotate (4 * (g + 1))
  let hr₀ := fullCycle_finRotate (4 * (g + 1)) hN
  let s₀ := α.1.1 * r₀
  let S₀ := orbitMins hr₀ s₀
  let spec := nonMap_bwdInv g α
  let hS₀ := spec.choose
  let τ₀ := pickMaxPos hr₀ S₀ hS₀
  let hloop := bwdLoop_inv r₀ s₀ τ₀ spec.choose_spec
  let hr_b : FullCycle (bwdLoop r₀ s₀ τ₀).1 := hloop.1.choose
  let q := pos hr_b
  let α_rec : Perm (Fin (4 * (g + 1))) := q * α.1.1 * q⁻¹
  have hinv_α : α_rec * α_rec = 1 := by
    dsimp only [α_rec]
    calc (q * α.1.1 * q⁻¹) * (q * α.1.1 * q⁻¹)
        = q * (α.1.1 * α.1.1) * q⁻¹ := by group
      _ = q * 1 * q⁻¹ := by rw [α.1.2.1]
      _ = 1 := by group
  have hfpf_α : ∀ x, α_rec x ≠ x := fun x => by
    obtain ⟨w, rfl⟩ : ∃ w, q w = x := ⟨q⁻¹ x, by simp⟩
    dsimp only [α_rec]
    rw [Perm.mul_apply, Perm.mul_apply, show q⁻¹ (q w) = w by simp, q.injective.ne_iff]
    exact α.1.2.2 w
  have hsb : (bwdLoop r₀ s₀ τ₀).2 = α.1.1 * (bwdLoop r₀ s₀ τ₀).1 :=
    bwdLoop_mul α.1.1 r₀ s₀ τ₀ rfl
  have hconj_s : α_rec * r₀ = q * (bwdLoop r₀ s₀ τ₀).2 * q⁻¹ := by
    dsimp only [α_rec, q]
    calc (pos hr_b * α.1.1 * (pos hr_b)⁻¹) * r₀
        = (pos hr_b * α.1.1 * (pos hr_b)⁻¹) * (pos hr_b * (bwdLoop r₀ s₀ τ₀).1 * (pos hr_b)⁻¹) := by
          congr 1; exact (pos_conj hr_b).symm
      _ = pos hr_b * (α.1.1 * (bwdLoop r₀ s₀ τ₀).1) * (pos hr_b)⁻¹ := by group
      _ = pos hr_b * (bwdLoop r₀ s₀ τ₀).2 * (pos hr_b)⁻¹ := by rw [← hsb]
  have hsb_full : FullCycle (bwdLoop r₀ s₀ τ₀).2 :=
    (orbitCount_eq_one_iff hN _).mp hloop.2
  have hfull_rec : FullCycle (α_rec * r₀) := by
    rw [hconj_s]
    refine ⟨hsb_full.1.conj, fun x => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, q w = x := ⟨q⁻¹ x, by simp⟩
    rw [Perm.mul_apply, Perm.mul_apply, show q⁻¹ (q w) = w by simp, q.injective.ne_iff]
    exact hsb_full.2 w
  have hτ0_b : τ₀ ≠ 0 := hloop.1.choose_spec.2.2.1
  have hτ_rec0 : q τ₀ ≠ 0 := by
    intro e
    apply hτ0_b
    apply q.injective
    rw [e, pos_zero hr_b]
  have hsτ_ne : (bwdLoop r₀ s₀ τ₀).2⁻¹ τ₀ ≠ τ₀ := by
    intro e
    apply hsb_full.2 τ₀
    have := congrArg (bwdLoop r₀ s₀ τ₀).2 e
    simpa using this.symm
  have hdrop_b : pos hr_b τ₀ < pos hr_b ((bwdLoop r₀ s₀ τ₀).2⁻¹ τ₀) := by
    rcases hloop.1.choose_spec.2.2.2.2 with ⟨hfix, _⟩ | hlt
    · exact absurd hfix hsτ_ne
    · exact hlt
  have hτ_drop : q τ₀ < (α_rec * r₀)⁻¹ (q τ₀) := by
    have hinv_eq : (α_rec * r₀)⁻¹ (q τ₀) = q ((bwdLoop r₀ s₀ τ₀).2⁻¹ τ₀) := by
      rw [hconj_s, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
      simp only [Perm.mul_apply]
      rw [show q⁻¹ (q τ₀) = τ₀ by simp]
    rw [hinv_eq]
    exact hdrop_b
  have hmem_drop : q τ₀ ∈ drops α_rec :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_rec0, hτ_drop⟩
  ⟨⟨α_rec, hinv_α, hfpf_α, hfull_rec.1, hfull_rec.2⟩, ⟨q τ₀, hmem_drop⟩⟩

private noncomputable def chapuyEquiv (g : ℕ) : MapPair g ≃ NonMapFPF g where
  toFun := chapuyFwd g
  invFun := chapuyBwd g
  left_inv p := by
    have : NeZero (4 * (g + 1)) := ⟨by omega⟩
    have hN : 2 ≤ 4 * (g + 1) := by omega
    set r₀ := finRotate (4 * (g + 1))
    set s₀ := p.1.1 * r₀
    set hloop_f := fwdLoop_inv r₀ s₀ p.2.1 (mapInvol_fwdInv g p)
    set hr_f : FullCycle (fwdLoop r₀ s₀ p.2.1).1 := hloop_f.1.choose
    set qf := pos hr_f
    set α_out := chapuyFwd g p
    have hα_out : α_out.1.1 = qf * p.1.1 * qf⁻¹ := rfl
    have hsf : (fwdLoop r₀ s₀ p.2.1).2 = p.1.1 * (fwdLoop r₀ s₀ p.2.1).1 :=
      fwdLoop_mul p.1.1 r₀ s₀ p.2.1 rfl
    have hr₀_eq : r₀ = qf * (fwdLoop r₀ s₀ p.2.1).1 * qf⁻¹ := (pos_conj hr_f).symm
    have hs₀_out : α_out.1.1 * r₀ = qf * (fwdLoop r₀ s₀ p.2.1).2 * qf⁻¹ := by
      calc α_out.1.1 * r₀
          = (qf * p.1.1 * qf⁻¹) * (qf * (fwdLoop r₀ s₀ p.2.1).1 * qf⁻¹) := by
            rw [hα_out]; congr 1
        _ = qf * (p.1.1 * (fwdLoop r₀ s₀ p.2.1).1) * qf⁻¹ := by group
        _ = qf * (fwdLoop r₀ s₀ p.2.1).2 * qf⁻¹ := by rw [← hsf]
    set hr₀ := fullCycle_finRotate (4 * (g + 1)) hN
    set spec_b := nonMap_bwdInv g α_out
    set hS₀ := spec_b.choose
    set τ₀ := pickMaxPos hr₀ (orbitMins hr₀ (α_out.1.1 * r₀)) hS₀
    have hτ₀_eq : τ₀ = qf p.2.1 := by
      have hp_r : FullCycle (qf * (fwdLoop r₀ s₀ p.2.1).1 * qf⁻¹) := by
        rw [← hr₀_eq]; exact hr₀
      have hmins_img : orbitMins hr₀ (α_out.1.1 * r₀) =
          (orbitMins hr_f (fwdLoop r₀ s₀ p.2.1).2).image qf := by
        rw [hs₀_out, ← orbitMins_conj hr_f hp_r (pos_zero hr_f)]
        congr 1
      have hpos_qf : ∀ z, pos hr₀ (qf z) = pos hr_f z := fun z => by
        have h1 := pos_conj_perm hr_f hp_r (pos_zero hr_f)
        rw [pos_congr hp_r hr₀ hr₀_eq.symm] at h1
        rw [h1, Perm.mul_apply]; simp
      have hτ_min := hloop_f.2 hr_f
      have hτ_in : p.2.1 ∈ orbitMins hr_f (fwdLoop r₀ s₀ p.2.1).2 := by
        rw [mem_orbitMins_iff hr_f]; exact hτ_min.symm
      have hord_f := hloop_f.1.choose_spec.2.2.2.1
      refine pickMaxPos_eq hr₀ hS₀ (by rw [hmins_img]; exact Finset.mem_image_of_mem qf hτ_in) ?_
      intro y hy
      rw [hmins_img, Finset.mem_image] at hy
      obtain ⟨m, hm, rfl⟩ := hy
      rw [hpos_qf, hpos_qf]
      by_cases hmτ : m = p.2.1
      · rw [hmτ]
      · have hm_ne : m ≠ orbitMin hr_f (fwdLoop r₀ s₀ p.2.1).2 p.2.1 := by
          rw [← hτ_min]; exact hmτ
        exact le_of_lt (hord_f m hm hm_ne |>.trans_eq (by rw [← hτ_min]))
    have hbwd_end : bwdLoop r₀ (α_out.1.1 * r₀) τ₀ = (qf * r₀ * qf⁻¹, qf * s₀ * qf⁻¹) := by
      rw [hτ₀_eq, hs₀_out]
      conv_lhs => arg 1; rw [hr₀_eq]
      rw [bwdLoop_conj _ _ qf (pos_zero hr_f), bwdLoop_fwdLoop r₀ s₀ p.2.1 (mapInvol_fwdInv g p)]
      have hcnt1 : orbitCount s₀ = 1 :=
        (orbitCount_eq_one_iff hN s₀).mpr ⟨p.1.2.2.2.1, p.1.2.2.2.2⟩
      have hbwd_base : bwdLoop r₀ s₀ p.2.1 = (r₀, s₀) := by
        rw [bwdLoop, dif_neg (fun hc => by have := hc.2.1; omega)]
      rw [hbwd_base]
    set hloop_b := bwdLoop_inv r₀ (α_out.1.1 * r₀) τ₀ spec_b.choose_spec
    set hr_b : FullCycle (bwdLoop r₀ (α_out.1.1 * r₀) τ₀).1 := hloop_b.1.choose
    set qb := pos hr_b
    have hqb_eq : qb = qf⁻¹ := by
      have hr_b_eq : (bwdLoop r₀ (α_out.1.1 * r₀) τ₀).1 = qf * r₀ * qf⁻¹ := by
        rw [hbwd_end]
      have hp_b : FullCycle (qf * r₀ * qf⁻¹) := by
        rw [← hr_b_eq]; exact hr_b
      have h1 := pos_conj_perm hr₀ hp_b (pos_zero hr_f)
      rw [pos_finRotate hN, one_mul] at h1
      rw [← h1]
      exact pos_congr hr_b hp_b hr_b_eq
    refine mapPair_ext (Subtype.ext ?_) ?_
    · change qb * α_out.1.1 * qb⁻¹ = p.1.1
      rw [hqb_eq, hα_out]
      group
    · change qb τ₀ = p.2.1
      rw [hqb_eq, hτ₀_eq]
      simp
  right_inv α := by
    have : NeZero (4 * (g + 1)) := ⟨by omega⟩
    have hN : 2 ≤ 4 * (g + 1) := by omega
    set r₀ := finRotate (4 * (g + 1))
    set hr₀ := fullCycle_finRotate (4 * (g + 1)) hN
    set s₀ := α.1.1 * r₀
    set spec_b := nonMap_bwdInv g α
    set hS₀ := spec_b.choose
    set τ₀ := pickMaxPos hr₀ (orbitMins hr₀ s₀) hS₀
    set hloop_b := bwdLoop_inv r₀ s₀ τ₀ spec_b.choose_spec
    set hr_b : FullCycle (bwdLoop r₀ s₀ τ₀).1 := hloop_b.1.choose
    set qb := pos hr_b
    set p_rec := chapuyBwd g α
    have hα_rec : p_rec.1.1 = qb * α.1.1 * qb⁻¹ := rfl
    have hτ_rec : p_rec.2.1 = qb τ₀ := rfl
    have hsb : (bwdLoop r₀ s₀ τ₀).2 = α.1.1 * (bwdLoop r₀ s₀ τ₀).1 :=
      bwdLoop_mul α.1.1 r₀ s₀ τ₀ rfl
    have hr₀_eq : r₀ = qb * (bwdLoop r₀ s₀ τ₀).1 * qb⁻¹ := (pos_conj hr_b).symm
    have hs₀_rec : p_rec.1.1 * r₀ = qb * (bwdLoop r₀ s₀ τ₀).2 * qb⁻¹ := by
      calc p_rec.1.1 * r₀
          = (qb * α.1.1 * qb⁻¹) * (qb * (bwdLoop r₀ s₀ τ₀).1 * qb⁻¹) := by
            rw [hα_rec]; congr 1
        _ = qb * (α.1.1 * (bwdLoop r₀ s₀ τ₀).1) * qb⁻¹ := by group
        _ = qb * (bwdLoop r₀ s₀ τ₀).2 * qb⁻¹ := by rw [← hsb]
    have hfwd_end : fwdLoop r₀ (p_rec.1.1 * r₀) p_rec.2.1 = (qb * r₀ * qb⁻¹, qb * s₀ * qb⁻¹) := by
      rw [hτ_rec, hs₀_rec]
      conv_lhs => arg 1; rw [hr₀_eq]
      rw [fwdLoop_conj _ _ qb (pos_zero hr_b), fwdLoop_bwdLoop r₀ s₀ τ₀ spec_b.choose_spec]
      have hτ₀_min : τ₀ = orbitMin hr₀ s₀ τ₀ :=
        ((mem_orbitMins_iff hr₀).mp (pickMaxPos_mem hr₀ hS₀)).symm
      have hfwd_base : fwdLoop r₀ s₀ τ₀ = (r₀, s₀) := by
        rw [fwdLoop, dif_neg (fun hc => by
          obtain ⟨hr0, hne⟩ := hc.1
          have : hr0 = hr₀ := Subsingleton.elim _ _
          subst this
          exact hne hτ₀_min)]
      rw [hfwd_base]
    set hloop_f := fwdLoop_inv r₀ (p_rec.1.1 * r₀) p_rec.2.1 (mapInvol_fwdInv g p_rec)
    set hr_f : FullCycle (fwdLoop r₀ (p_rec.1.1 * r₀) p_rec.2.1).1 := hloop_f.1.choose
    set qf := pos hr_f
    have hqf_eq : qf = qb⁻¹ := by
      have hr_f_eq : (fwdLoop r₀ (p_rec.1.1 * r₀) p_rec.2.1).1 = qb * r₀ * qb⁻¹ := by
        rw [hfwd_end]
      have hp_f : FullCycle (qb * r₀ * qb⁻¹) := by
        rw [← hr_f_eq]; exact hr_f
      have h1 := pos_conj_perm hr₀ hp_f (pos_zero hr_b)
      rw [pos_finRotate hN, one_mul] at h1
      rw [← h1]
      exact pos_congr hr_f hp_f hr_f_eq
    apply Subtype.ext
    apply Subtype.ext
    change qf * p_rec.1.1 * qf⁻¹ = α.1.1
    rw [hqf_eq, hα_rec]
    group

private noncomputable def mapPairProdEquiv (g : ℕ) :
    MapPair g ≃ MapInvol g × Fin (2 * (g + 1)) :=
  (Equiv.sigmaCongrRight fun α => Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; exact card_drops g α)).trans (Equiv.sigmaEquivProd _ _)

private noncomputable def fpfPartitionEquiv (g : ℕ) :
    FPFInvol (4 * (g + 1)) ≃ MapInvol g ⊕ NonMapFPF g :=
  let e1 : FPFInvol (4 * (g + 1)) ≃
      { α : FPFInvol (4 * (g + 1)) // FullCycle (α.1 * finRotate (4 * (g + 1))) } ⊕ NonMapFPF g :=
    (Equiv.sumCompl (fun α : FPFInvol (4 * (g + 1)) =>
      FullCycle (α.1 * finRotate (4 * (g + 1))))).symm
  let e2 : { α : FPFInvol (4 * (g + 1)) // FullCycle (α.1 * finRotate (4 * (g + 1))) } ≃ MapInvol g :=
    { toFun := fun α => ⟨α.1.1, α.1.2.1, α.1.2.2, α.2.1, α.2.2⟩
      invFun := fun α => ⟨⟨α.1, α.2.1, α.2.2.1⟩, ⟨α.2.2.2.1, α.2.2.2.2⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  e1.trans (Equiv.sumCongr e2 (Equiv.refl _))

noncomputable instance (g : ℕ) : Fintype (MapInvol g) :=
  inferInstanceAs (Fintype { α : Perm (Fin (4 * (g + 1))) //
    α * α = 1 ∧ (∀ x, α x ≠ x) ∧
    (α * finRotate (4 * (g + 1))).IsCycle ∧ ∀ x, (α * finRotate (4 * (g + 1))) x ≠ x })

noncomputable instance (g : ℕ) : Fintype (NonMapFPF g) :=
  inferInstanceAs (Fintype { α : FPFInvol (4 * (g + 1)) //
    ¬ FullCycle (α.1 * finRotate (4 * (g + 1))) })

private lemma mapCount_succ_mul (g : ℕ) :
    mapCount (g + 1) * (2 * (g + 1) + 1) = oddDoubleFact (4 * (g + 1) - 1) := by
  have h1 : Nat.card (FPFInvol (4 * (g + 1))) =
      Nat.card (MapInvol g) + Nat.card (NonMapFPF g) := by
    rw [Nat.card_congr (fpfPartitionEquiv g), Nat.card_sum]
  have h2 : Nat.card (NonMapFPF g) = Nat.card (MapInvol g) * (2 * (g + 1)) := by
    rw [← Nat.card_congr (chapuyEquiv g), Nat.card_congr (mapPairProdEquiv g),
      Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (2 * (g + 1))), Fintype.card_fin]
  have h3 : Nat.card (FPFInvol (4 * (g + 1))) = oddDoubleFact (4 * (g + 1) - 1) := by
    rw [show 4 * (g + 1) = 2 * (2 * (g + 1)) by ring, card_fpfInvol]
  dsimp only [mapCount]
  rw [← h3, h1, h2]
  ring

private lemma main_formula :
    ∀ n : ℕ,
      mapCount n = (4 * n).factorial / (2 ^ (2 * n) * (2 * n + 1).factorial) ∧
        mapCount n = oddDoubleFact (4 * n - 1) / (2 * n + 1)
  | 0 => by
    simp [mapCount, oddDoubleFact]
  | g + 1 => by
    have hm := mapCount_succ_mul g
    have h2 : mapCount (g + 1) = oddDoubleFact (4 * (g + 1) - 1) / (2 * (g + 1) + 1) := by
      rw [← hm, Nat.mul_div_cancel _ (by omega)]
    have hodd := oddDoubleFact_mul_pow_fact (2 * (g + 1))
    have h4 : 2 * (2 * (g + 1)) = 4 * (g + 1) := by ring
    rw [h4] at hodd
    have hmul : mapCount (g + 1) * (2 ^ (2 * (g + 1)) * (2 * (g + 1) + 1).factorial) =
        (4 * (g + 1)).factorial := by
      rw [Nat.factorial_succ (2 * (g + 1))]
      calc mapCount (g + 1) * (2 ^ (2 * (g + 1)) * ((2 * (g + 1) + 1) * (2 * (g + 1)).factorial))
          = (mapCount (g + 1) * (2 * (g + 1) + 1)) * (2 ^ (2 * (g + 1)) * (2 * (g + 1)).factorial) := by ring
        _ = oddDoubleFact (4 * (g + 1) - 1) * (2 ^ (2 * (g + 1)) * (2 * (g + 1)).factorial) := by rw [hm]
        _ = (4 * (g + 1)).factorial := hodd
    have hpos : 0 < 2 ^ (2 * (g + 1)) * (2 * (g + 1) + 1).factorial :=
      mul_pos (pow_pos (by omega) _) (Nat.factorial_pos _)
    have h1 : mapCount (g + 1) =
        (4 * (g + 1)).factorial / (2 ^ (2 * (g + 1)) * (2 * (g + 1) + 1).factorial) :=
      Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hmul
    exact ⟨h1, h2⟩

end ClassicalEnum

end OMA.P_oeis_a035319

theorem OMA.solution : type_of% @OMA.S_oeis_a035319.main :=
  OMA.P_oeis_a035319.main_formula
