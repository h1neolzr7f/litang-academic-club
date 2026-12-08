import OMAStatements.S_mo_484164

-- Problem: Action of torus on Laurent polynomials (MathOverflow 484164)
-- Proof:
-- 1. Since Kˣ × Kˣ is a group, left multiplication by Kˣ × Kˣ is transitive,
--    so fullOrbit u = fullOrbit v for all u, v.
-- 2. For ¬ FiniteFixedOrbits, take K = ℂ, a = (2, 3), f = X - 1, g = Y - 1.
--    Then 2 and 3 are multiplicatively independent over ℤ, and the orbits of
--    u_k = (1, 3^k) for k ∈ ℤ are pairwise distinct maximal-ideal orbits each
--    containing a point vanishing on f (at m = 0) and a point vanishing on g
--    (at m = -k).
-- Credit: @h1neolzr7f

namespace OMA.Mo484164Proof

open OMA.S_mo_484164

private lemma fullOrbit_eq (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ) :
    fullOrbit u = fullOrbit v := by
  ext P
  simp only [fullOrbit, Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * u * v⁻¹, by simp [mul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * v * u⁻¹, by simp [mul_assoc]⟩

private lemma two_three_pow_eq (a b : ℕ) (h : (2 : ℕ) ^ a = 3 ^ b) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha0
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    rw [h] at h2
    have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega
  subst ha
  simp only [pow_zero] at h
  have hb : b = 0 := by
    by_contra hb0
    have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 hb0
    rw [← h] at h3
    omega
  exact ⟨rfl, hb⟩

private lemma two_three_mul_pow_eq_one (a b : ℕ) (h : (2 : ℕ) ^ a * 3 ^ b = 1) :
    a = 0 ∧ b = 0 := by
  have h2 : (2 : ℕ) ^ a = 1 := Nat.eq_one_of_mul_eq_one_right h
  have h3 : (3 : ℕ) ^ b = 1 := Nat.eq_one_of_mul_eq_one_left h
  have ha : a = 0 := by
    by_contra ha0
    have := dvd_pow_self 2 ha0
    rw [h2] at this
    omega
  have hb : b = 0 := by
    by_contra hb0
    have := dvd_pow_self 3 hb0
    rw [h3] at this
    omega
  exact ⟨ha, hb⟩

private lemma two_three_indep (m n : ℤ) (h : (2 : ℂ) ^ m * (3 : ℂ) ^ n = 1) :
    m = 0 ∧ n = 0 := by
  have hq : (2 : ℚ) ^ m * (3 : ℚ) ^ n = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  rcases le_or_gt 0 m with hm | hm <;> rcases le_or_gt 0 n with hn | hn
  · lift m to ℕ using hm
    lift n to ℕ using hn
    have hnat : (2 : ℕ) ^ m * 3 ^ n = 1 := by
      apply Nat.cast_injective (R := ℚ)
      simpa using hq
    rcases two_three_mul_pow_eq_one m n hnat with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · lift m to ℕ using hm
    have hn' : 0 ≤ -n := by omega
    lift -n to ℕ using hn' with k hk
    have hn_eq : n = -(k : ℤ) := by omega
    rw [hn_eq, zpow_neg, zpow_natCast, zpow_natCast] at hq
    have h3ne : ((3 : ℚ) ^ k) ≠ 0 := by positivity
    have hq2 : (2 : ℚ) ^ m = (3 : ℚ) ^ k := by
      have := congrArg (· * (3 : ℚ) ^ k) hq
      simpa [mul_assoc, inv_mul_cancel₀ h3ne] using this
    have hnat : (2 : ℕ) ^ m = 3 ^ k := by
      apply Nat.cast_injective (R := ℚ)
      simpa using hq2
    rcases two_three_pow_eq m k hnat with ⟨rfl, rfl⟩
    omega
  · have hm' : 0 ≤ -m := by omega
    lift -m to ℕ using hm' with k hk
    lift n to ℕ using hn
    have hm_eq : m = -(k : ℤ) := by omega
    rw [hm_eq, zpow_neg, zpow_natCast, zpow_natCast] at hq
    have h2ne : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have hq2 : (2 : ℚ) ^ k = (3 : ℚ) ^ n := by
      have := congrArg ((2 : ℚ) ^ k * ·) hq
      simpa [mul_assoc, mul_inv_cancel₀ h2ne] using this.symm
    have hnat : (2 : ℕ) ^ k = 3 ^ n := by
      apply Nat.cast_injective (R := ℚ)
      simpa using hq2
    rcases two_three_pow_eq k n hnat with ⟨rfl, rfl⟩
    omega
  · have hm' : 0 ≤ -m := by omega
    have hn' : 0 ≤ -n := by omega
    lift -m to ℕ using hm' with j hj
    lift -n to ℕ using hn' with k hk
    have hm_eq : m = -(j : ℤ) := by omega
    have hn_eq : n = -(k : ℤ) := by omega
    rw [hm_eq, hn_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hq
    have h2ne : ((2 : ℚ) ^ j) ≠ 0 := by positivity
    have h3ne : ((3 : ℚ) ^ k) ≠ 0 := by positivity
    have hq2 : (2 : ℚ) ^ j * (3 : ℚ) ^ k = 1 := by
      have h1 := congrArg (· * ((2 : ℚ) ^ j * (3 : ℚ) ^ k)) hq
      have hcancel : ((2 : ℚ) ^ j)⁻¹ * ((3 : ℚ) ^ k)⁻¹ * ((2 : ℚ) ^ j * (3 : ℚ) ^ k) = 1 := by
        field_simp [h2ne, h3ne]
      rw [hcancel, one_mul] at h1
      exact h1.symm
    have hnat : (2 : ℕ) ^ j * 3 ^ k = 1 := by
      apply Nat.cast_injective (R := ℚ)
      simpa using hq2
    rcases two_three_mul_pow_eq_one j k hnat with ⟨rfl, rfl⟩
    omega

private lemma evaluate_single (u : ℂˣ × ℂˣ) (m : ℤ × ℤ) (c : ℂ) :
    evaluate u (AddMonoidAlgebra.single m c) = c * (u.1 : ℂ) ^ m.1 * (u.2 : ℂ) ^ m.2 := by
  simp only [evaluate, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd]
  ring

private lemma point_isMaximal (u : ℂˣ × ℂˣ) : Ideal.IsMaximal (point u) := by
  have hsurj : Function.Surjective (evaluate u).toRingHom := by
    intro c
    refine ⟨AddMonoidAlgebra.single (0, 0) c, ?_⟩
    change evaluate u (AddMonoidAlgebra.single (0, 0) c) = c
    rw [evaluate_single]
    simp
  exact RingHom.ker_isMaximal_of_surjective (evaluate u).toRingHom hsurj

private lemma point_injective : Function.Injective (@point ℂ _) := by
  intro u v huv
  have h1 : AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (u.1 : ℂ) ∈ point u := by
    change evaluate u _ = 0
    rw [map_sub, evaluate_single, evaluate_single]
    simp
  rw [huv] at h1
  have hv1 : (v.1 : ℂ) = (u.1 : ℂ) := by
    change evaluate v _ = 0 at h1
    rw [map_sub, evaluate_single, evaluate_single] at h1
    simp only [zpow_one, zpow_zero, one_mul, mul_one] at h1
    exact sub_eq_zero.mp h1
  have h2 : AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (u.2 : ℂ) ∈ point u := by
    change evaluate u _ = 0
    rw [map_sub, evaluate_single, evaluate_single]
    simp
  rw [huv] at h2
  have hv2 : (v.2 : ℂ) = (u.2 : ℂ) := by
    change evaluate v _ = 0 at h2
    rw [map_sub, evaluate_single, evaluate_single] at h2
    simp only [zpow_one, zpow_zero, one_mul, mul_one] at h2
    exact sub_eq_zero.mp h2
  exact Prod.ext (Units.ext hv1.symm) (Units.ext hv2.symm)

private lemma prod_zpow (x : ℂˣ × ℂˣ) (m : ℤ) : x ^ m = (x.1 ^ m, x.2 ^ m) := by
  cases m with
  | ofNat n =>
    simp [Prod.pow_def]
  | negSucc n =>
    simp [zpow_negSucc, Prod.pow_def]

private lemma not_finiteFixedOrbits : ¬ FiniteFixedOrbits := by
  intro hfin
  let u2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let u3 : ℂˣ := Units.mk0 (3 : ℂ) (by norm_num)
  let a : ℂˣ × ℂˣ := (u2, u3)
  have hindep : ∀ m n : ℤ, (a.1 : ℂ) ^ m * (a.2 : ℂ) ^ n = 1 → m = 0 ∧ n = 0 := by
    intro m n h
    exact two_three_indep m n (by simpa [a, u2, u3] using h)
  let f : Laurent ℂ := AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : ℂ)
  let g : Laurent ℂ := AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : ℂ)
  have hf_card : 1 < f.coeff.support.card := by
    rw [Finset.one_lt_card]
    refine ⟨((1 : ℤ), (0 : ℤ)), ?_, ((0 : ℤ), (0 : ℤ)), ?_, by decide⟩
    · rw [Finsupp.mem_support_iff]
      simp [f]
    · rw [Finsupp.mem_support_iff]
      simp [f]
  have hg_card : 1 < g.coeff.support.card := by
    rw [Finset.one_lt_card]
    refine ⟨((0 : ℤ), (1 : ℤ)), ?_, ((0 : ℤ), (0 : ℤ)), ?_, by decide⟩
    · rw [Finsupp.mem_support_iff]
      simp [g]
    · rw [Finsupp.mem_support_iff]
      simp [g]
  have hSfin := hfin ℂ a hindep f g hf_card hg_card
  let fam : ℤ → Set (Ideal (Laurent ℂ)) := fun k => orbit a (1, u3 ^ k)
  have hmem : ∀ k : ℤ, fam k ∈ {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
      ∃ u, O = orbit a u ∧ (∃ P ∈ O, f ∈ P) ∧ (∃ Q ∈ O, g ∈ Q)} := by
    intro k
    refine ⟨?_, (1, u3 ^ k), rfl, ?_, ?_⟩
    · rintro P ⟨m, rfl⟩
      exact point_isMaximal _
    · refine ⟨point (a ^ (0 : ℤ) * (1, u3 ^ k)), ⟨0, rfl⟩, ?_⟩
      change evaluate _ f = 0
      simp only [f, map_sub, evaluate_single, zpow_zero, one_mul,
        Units.val_one, zpow_one, mul_one, sub_self]
    · refine ⟨point (a ^ (-k) * (1, u3 ^ k)), ⟨-k, rfl⟩, ?_⟩
      change evaluate _ g = 0
      rw [map_sub, evaluate_single, evaluate_single]
      have h2 : ((a ^ (-k) * (1, u3 ^ k)).2 : ℂ) = 1 := by
        have : (a ^ (-k) * (1, u3 ^ k)).2 = 1 := by
          rw [prod_zpow]
          simp [a, zpow_neg, inv_mul_cancel]
        rw [this, Units.val_one]
      rw [h2]
      simp
  have hinj : Function.Injective fam := by
    intro k l hkl
    have hpt : point (1, u3 ^ k) ∈ orbit a (1, u3 ^ l) := by
      have h0 : point (1, u3 ^ k) ∈ fam k := ⟨0, by simp⟩
      rwa [hkl] at h0
    rcases hpt with ⟨m, hm⟩
    have hu : a ^ m * (1, u3 ^ l) = (1, u3 ^ k) := point_injective hm
    have h1 : (a.1 : ℂ) ^ m * (a.2 : ℂ) ^ (0 : ℤ) = 1 := by
      have hfst := congrArg (fun x : ℂˣ × ℂˣ => (x.1 : ℂ)) hu
      rw [prod_zpow] at hfst
      simpa using hfst
    have hm0 : m = 0 := (hindep m 0 h1).1
    subst hm0
    have hsnd := congrArg (fun x : ℂˣ × ℂˣ => (x.2 : ℂ)) hu
    simp only [zpow_zero, one_mul] at hsnd
    have h3 : (a.1 : ℂ) ^ (0 : ℤ) * (a.2 : ℂ) ^ (l - k) = 1 := by
      have hne : ((u3 : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ u3.ne_zero
      simp only [a, zpow_zero, one_mul, zpow_sub₀ u3.ne_zero]
      rw [div_eq_one_iff_eq hne]
      simpa [u3] using hsnd
    have hlk : l - k = 0 := (hindep 0 (l - k) h3).2
    omega
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hSfin

theorem main_proof : (∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ),
    fullOrbit u = fullOrbit v) ∧ ¬ FiniteFixedOrbits :=
  ⟨fullOrbit_eq, not_finiteFixedOrbits⟩

end OMA.Mo484164Proof

theorem OMA.solution : type_of% @OMA.S_mo_484164.main :=
  OMA.Mo484164Proof.main_proof
