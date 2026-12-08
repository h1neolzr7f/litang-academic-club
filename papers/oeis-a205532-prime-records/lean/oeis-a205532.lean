import OMAStatements.S_oeis_a205532

open OMA.S_oeis_a205532 Polynomial

namespace OEISA205532Proof

/-! ### Section 1: Polynomial Frobenius Lemma -/

private lemma jacobiSym_prime (p : ℕ) [fp : Fact p.Prime] (a : ℤ) :
    jacobiSym a p = legendreSym p a := by
  simp only [jacobiSym, Nat.primeFactorsList_prime fp.1, List.pmap, List.prod_cons,
    List.prod_nil, mul_one]

private lemma modByMonic_eq_of_dvd_sub {R : Type*} [CommRing R] {f g r : R[X]}
    (hf : f.Monic) (hr : r.degree < f.degree) (hdvd : f ∣ g - r) : g %ₘ f = r := by
  rcases hdvd with ⟨q, hq⟩
  exact (Polynomial.div_modByMonic_unique q r hf ⟨by linear_combination -hq, hr⟩).2

private lemma quad_monic_and_degree {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (X ^ 2 - C c * X + 1 : R[X]).Monic ∧ (X ^ 2 - C c * X + 1 : R[X]).degree = 2 := by
  have h1 : (X ^ 2 - C c * X + 1 : R[X]) = X ^ 2 + (-C c * X + 1) := by ring
  have hdegX2 : (X ^ 2 : R[X]).degree = 2 := by simp [Polynomial.degree_X_pow]
  have hlt : (-C c * X + 1 : R[X]).degree < (X ^ 2 : R[X]).degree := by
    rw [hdegX2]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hC : (-C c : R[X]).degree ≤ 0 := by
        rw [← map_neg]
        exact Polynomial.degree_C_le
      have hX : (X : R[X]).degree = 1 := Polynomial.degree_X
      calc (-C c : R[X]).degree + (X : R[X]).degree ≤ 0 + 1 := add_le_add hC hX.le
        _ < 2 := by decide
    · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
  rw [h1]
  refine ⟨(Polynomial.monic_X_pow 2).add_of_left hlt, ?_⟩
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hdegX2]

private lemma degree_C_lt_quad {R : Type*} [CommRing R] [Nontrivial R] (c a : R) :
    (C a : R[X]).degree < (X ^ 2 - C c * X + 1 : R[X]).degree := by
  rw [(quad_monic_and_degree c).2]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

private lemma frobenius_poly_congr {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (c : ZMod p)
    (hd : (c ^ 2 - 4) ^ (p / 2) = -1) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C c * X + 1) = C (5 + 2 * c) := by
  have : Fact p.Prime := ⟨hp⟩
  set f : (ZMod p)[X] := X ^ 2 - C c * X + 1
  obtain ⟨hf_monic, _⟩ := quad_monic_and_degree c
  refine modByMonic_eq_of_dvd_sub hf_monic (degree_C_lt_quad c (5 + 2 * c)) ?_
  set I : Ideal (ZMod p)[X] := Ideal.span {f}
  set π : (ZMod p)[X] →+* (ZMod p)[X] ⧸ I := Ideal.Quotient.mk I
  have hπf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  suffices h0 : π ((X + 2) ^ (p + 1) - C (5 + 2 * c)) = 0 by
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hsq : π (2 * X - C c) ^ 2 = π (C (c ^ 2 - 4)) := by
    have hpoly : (2 * X - C c : (ZMod p)[X]) ^ 2 - C (c ^ 2 - 4) = 4 * f := by
      simp only [f, map_sub, map_pow, map_ofNat]
      ring
    have hsub : π ((2 * X - C c) ^ 2 - C (c ^ 2 - 4)) = 0 := by
      rw [hpoly, map_mul, hπf, mul_zero]
    rw [map_sub, map_pow, sub_eq_zero] at hsub
    exact hsub
  have hp_odd : 2 * (p / 2) + 1 = p := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  have hpow1 : π ((2 * X - C c) ^ p) = -π (2 * X - C c) := by
    rw [map_pow]
    have hpeq : π (2 * X - C c) ^ p = π (2 * X - C c) ^ (2 * (p / 2) + 1) :=
      congrArg (fun n => π (2 * X - C c) ^ n) hp_odd.symm
    rw [hpeq, pow_succ, pow_mul, hsq, ← map_pow, ← C_pow, hd]
    simp only [map_neg, map_one, map_sub, map_mul, map_ofNat]
    ring
  have hpow2 : (2 * X - C c : (ZMod p)[X]) ^ p = 2 * X ^ p - C c := by
    have hrewrite : (2 * X - C c : (ZMod p)[X]) = C (2 : ZMod p) * X + C (-c) := by
      simp [map_neg, map_ofNat]
      ring
    rw [hrewrite, add_pow_char, mul_pow, ← C_pow, ← C_pow, ZMod.pow_card, ZMod.pow_card]
    simp [map_neg, map_ofNat]
    ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle hge)
  have hXp : π (X ^ p) = π (C c - X) := by
    have heq : π (2 * X ^ p - C c) = -π (2 * X - C c) := by rw [← hpow2, hpow1]
    have h2mul : π (C (2 : ZMod p)) * (π (X ^ p) - π (C c - X)) = 0 := by
      have hC2 : π (C (2 : ZMod p)) = 2 := by simp only [map_ofNat]
      rw [hC2]
      have h1 : π (2 * X ^ p - C c) + π (2 * X - C c) = 0 := by
        rw [heq]; ring
      simp only [map_sub, map_mul, map_ofNat] at h1 ⊢
      linear_combination h1
    have hinv := congrArg (fun z => π (C (2 : ZMod p)⁻¹) * z) h2mul
    simp only [mul_zero] at hinv
    rw [← mul_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ h2ne, map_one, map_one, one_mul] at hinv
    exact sub_eq_zero.1 hinv
  have hXadd : (X + 2 : (ZMod p)[X]) ^ p = X ^ p + 2 := by
    have hrewrite : (X + 2 : (ZMod p)[X]) = X + C (2 : ZMod p) := by simp only [map_ofNat]
    rw [hrewrite, add_pow_char, ← C_pow, ZMod.pow_card]
    simp only [map_ofNat]
  rw [pow_succ, hXadd, map_sub, map_mul, map_add, hXp]
  have hf0 : π X ^ 2 - π (C c) * π X + 1 = 0 := by
    simpa [f, map_add, map_sub, map_mul, map_pow, map_one] using hπf
  simp only [map_sub, map_add, map_mul, map_ofNat]
  linear_combination -hf0

private lemma jacobiSym_eq_neg_one_iff_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) :
    jacobiSym a p = -1 ↔ (a : ZMod p) ^ (p / 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [jacobiSym_prime]
  constructor
  · intro h
    have hpow := legendreSym.eq_pow p a
    rw [h] at hpow
    simpa using hpow.symm
  · intro h
    have hpow := legendreSym.eq_pow p a
    rw [h] at hpow
    rcases jacobiSym.trichotomy a p with h0 | h1 | hm1
    · rw [jacobiSym_prime] at h0
      rw [h0] at hpow
      exfalso
      simp at hpow
    · rw [jacobiSym_prime] at h1
      rw [h1] at hpow
      exfalso
      have h2 : (2 : ZMod p) = 0 := by
        have h1m : (1 : ZMod p) = -1 := by simpa using hpow
        linear_combination h1m
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
      exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
    · rwa [jacobiSym_prime] at hm1

private lemma test_iff_jacobiSym {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (y : ℕ) :
    test p y ↔ jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  constructor
  · intro h
    simpa [test, kron, hp2] using h.1
  · intro hj
    refine ⟨by simpa [kron, hp2] using hj, ?_, ?_⟩
    · have hd : ((y : ZMod p) ^ 2 - 4) ^ (p / 2) = -1 := by
        have h1 := (jacobiSym_eq_neg_one_iff_pow hp hp2 ((y : ℤ) ^ 2 - 4)).1 hj
        simpa using h1
      exact frobenius_poly_congr hp hp2 (y : ZMod p) hd
    · have hd : ((-(y : ZMod p)) ^ 2 - 4) ^ (p / 2) = -1 := by
        have h1 := (jacobiSym_eq_neg_one_iff_pow hp hp2 ((y : ℤ) ^ 2 - 4)).1 hj
        simpa [neg_sq] using h1
      have hcongr := frobenius_poly_congr hp hp2 (-(y : ZMod p)) hd
      simpa [map_neg, sub_neg_eq_add, mul_neg, sub_eq_add_neg] using hcongr

/-! ### Section 2: `a205535` at `p = 2` and relation to `leastNonres` for odd primes -/

private lemma a205535_eq_of_find {p y : ℕ} (hyp : y ≤ p) (ht : test p y)
    (hmin : ∀ z < y, ¬ test p z) : a205535 p = (y : ℤ) := by
  let _ : DecidablePred (fun z => z ≤ p ∧ test p z) := fun z => Classical.propDecidable _
  have hex : ∃ z ≤ p, test p z := ⟨y, hyp, ht⟩
  rw [a205535, dif_pos hex]
  congr 1
  refine le_antisymm (Nat.find_min' hex ⟨hyp, ht⟩) ?_
  by_contra hlt
  exact hmin _ (not_le.1 hlt) (Nat.find_spec hex).2

private lemma a205535_le_of_test {p y : ℕ} (hyp : y ≤ p) (ht : test p y) :
    a205535 p ≤ (y : ℤ) := by
  let _ : DecidablePred (fun z => z ≤ p ∧ test p z) := fun z => Classical.propDecidable _
  have hex : ∃ z ≤ p, test p z := ⟨y, hyp, ht⟩
  rw [a205535, dif_pos hex]
  exact_mod_cast Nat.find_min' hex ⟨hyp, ht⟩

private lemma a205535_two : a205535 2 = 1 := by
  have hnot0 : ¬ test 2 0 := by
    intro h
    have h1 := h.1
    simp only [kron, ite_true] at h1
    revert h1
    decide
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hm1 : (-1 : ZMod 2) = 1 := by decide
  have h51 : (5 : ZMod 2) = 1 := by decide
  have h20 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, h2z, map_zero]
  have hm1p : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← map_one C, ← map_neg C, hm1]
  have hnegX : (-X : (ZMod 2)[X]) = X := by
    have : (X + X : (ZMod 2)[X]) = 0 := by
      calc (X + X : (ZMod 2)[X]) = 2 * X := by ring
        _ = 0 := by rw [h20, zero_mul]
    linear_combination -this
  have hmod2 : ((X + 2 : (ZMod 2)[X]) ^ (2 + 1)) %ₘ (X ^ 2 - C (1 : ZMod 2) * X + 1) = C 1 := by
    have hf : (X ^ 2 - C (1 : ZMod 2) * X + 1 : (ZMod 2)[X]).Monic :=
      (quad_monic_and_degree (1 : ZMod 2)).1
    refine modByMonic_eq_of_dvd_sub hf (degree_C_lt_quad (1 : ZMod 2) 1) ⟨X + 1, ?_⟩
    rw [map_one, show (X + 2 : (ZMod 2)[X]) = X by rw [h20, add_zero], one_mul,
      show (X ^ 2 - X + 1 : (ZMod 2)[X]) = X ^ 2 + X + 1 by rw [sub_eq_add_neg, hnegX],
      show (X ^ 3 - 1 : (ZMod 2)[X]) = X ^ 3 + 1 by rw [sub_eq_add_neg, hm1p]]
    calc (X ^ 3 + 1 : (ZMod 2)[X])
        = (X ^ 2 + X + 1) * (X + 1) - 2 * X ^ 2 - 2 * X := by ring
      _ = (X ^ 2 + X + 1) * (X + 1) := by rw [h20]; ring
  have h1 : test 2 1 := by
    refine ⟨by simp only [kron, ite_true]; decide, ?_, ?_⟩
    · rw [Nat.cast_one, h51, h2z, mul_one, add_zero]
      exact hmod2
    · have hpoly : (X ^ 2 + C (1 : ZMod 2) * X + 1 : (ZMod 2)[X]) =
          X ^ 2 - C (1 : ZMod 2) * X + 1 := by
        rw [sub_eq_add_neg, ← neg_mul, ← map_neg, hm1]
      rw [Nat.cast_one, h51, h2z, mul_one, sub_zero, hpoly]
      exact hmod2
  exact a205535_eq_of_find (y := 1) (by omega) h1 (fun z hz => by
    have : z = 0 := by omega
    subst this
    exact hnot0)

private lemma exists_jacobiSym_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ jacobiSym (k : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hne
  refine ⟨a.val, ?_, a.val_lt, ?_⟩
  · by_contra h0
    have ha0 : a = 0 := by
      have : a.val = 0 := by omega
      exact (ZMod.val_eq_zero a).1 this
    exact ha ⟨0, by simp [ha0]⟩
  · rw [jacobiSym_prime, legendreSym.eq_neg_one_iff]
    simpa using ha

private lemma leastNonres_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ leastNonres p ∧ leastNonres p < p ∧
    (jacobiSym (leastNonres p : ℤ) p = -1 ∨ jacobiSym (-(leastNonres p : ℤ)) p = -1) ∧
    ∀ k : ℕ, 1 ≤ k → k < leastNonres p →
      jacobiSym (k : ℤ) p ≠ -1 ∧ jacobiSym (-(k : ℤ)) p ≠ -1 := by
  obtain ⟨k0, hk0_1, hk0_lt, hk0_j⟩ := exists_jacobiSym_neg_one hp hp2
  set S : Set ℕ := {k | 1 ≤ k ∧ (jacobiSym (↑k) p = -1 ∨ jacobiSym (-↑k) p = -1)}
  have hne : S.Nonempty := ⟨k0, hk0_1, Or.inl hk0_j⟩
  have hmem : leastNonres p ∈ S := Nat.sInf_mem hne
  have hle : leastNonres p ≤ k0 := Nat.sInf_le ⟨hk0_1, Or.inl hk0_j⟩
  refine ⟨hmem.1, lt_of_le_of_lt hle hk0_lt, hmem.2, ?_⟩
  intro k hk1 hklt
  constructor
  · intro h
    exact not_le_of_gt hklt (Nat.sInf_le ⟨hk1, Or.inl h⟩)
  · intro h
    exact not_le_of_gt hklt (Nat.sInf_le ⟨hk1, Or.inr h⟩)

private lemma jacobiSym_neg_one_of_mod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p % 4 = 3 → jacobiSym (-1) p = -1) ∧ (p % 4 = 1 → jacobiSym (-1) p = 1) := by
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact Nat.odd_iff.2 h
  have hneg := jacobiSym.at_neg_one hodd
  constructor
  · intro h3
    rw [hneg]
    have h4 : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod p 4, h3]; rfl
    rw [h4]; decide
  · intro h1
    rw [hneg]
    have h4 : (p : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod p 4, h1]; rfl
    rw [h4]; decide

private lemma a205535_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    a205535 p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hneg : jacobiSym (-1) p = -1 := (jacobiSym_neg_one_of_mod_four hp hp2).1 h3
  have hj0 : jacobiSym ((0 : ℕ) ^ 2 - 4 : ℤ) p = -1 := by
    have h4 : ((0 : ℕ) ^ 2 - 4 : ℤ) = (-1) * 2 ^ 2 := by norm_num
    rw [h4, jacobiSym.mul_left, hneg, jacobiSym.pow_left]
    have h2sq : (jacobiSym 2 p) ^ 2 = 1 := by
      rcases jacobiSym.trichotomy 2 p with h0 | h1 | hm1
      · exfalso
        rw [jacobiSym_prime] at h0
        have hz : ((2 : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p 2).1 h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
        exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [h2sq, mul_one]
  have ht0 : test p 0 := (test_iff_jacobiSym hp hp2 0).2 hj0
  exact a205535_eq_of_find (y := 0) (Nat.zero_le p) ht0 (fun z hz => by omega)

private lemma leastNonres_eq_one_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    leastNonres p = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hneg : jacobiSym (-1) p = -1 := (jacobiSym_neg_one_of_mod_four hp hp2).1 h3
  have hspec := leastNonres_spec hp hp2
  refine le_antisymm ?_ hspec.1
  exact Nat.sInf_le ⟨le_refl 1, Or.inr (by simpa using hneg)⟩

private lemma jacobiSym_eq_one_of_lt_leastNonres {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < leastNonres p) :
    jacobiSym (k : ℤ) p = 1 := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hspec := leastNonres_spec hp hp2
  have hkp : k < p := lt_trans hklt hspec.2.1
  have hne_neg : jacobiSym (k : ℤ) p ≠ -1 := (hspec.2.2.2 k hk1 hklt).1
  rcases jacobiSym.trichotomy (k : ℤ) p with h0 | h1' | hm1
  · exfalso
    rw [jacobiSym_prime] at h0
    have hdvd : (p : ℤ) ∣ (k : ℤ) := by
      have hz : ((k : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p (k : ℤ)).1 h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) p).1 hz
    have hdvdN : p ∣ k := Int.ofNat_dvd.1 hdvd
    exact not_le_of_gt hkp (Nat.le_of_dvd (by omega) hdvdN)
  · exact h1'
  · exact absurd hm1 hne_neg

private lemma leastNonres_jacobiSym_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    jacobiSym (leastNonres p : ℤ) p = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : jacobiSym (-1) p = 1 := (jacobiSym_neg_one_of_mod_four hp hp2).2 h1
  rcases (leastNonres_spec hp hp2).2.2.1 with h | h
  · exact h
  · rw [show (-(leastNonres p : ℤ)) = (-1) * (leastNonres p : ℤ) by ring,
      jacobiSym.mul_left, hneg1, one_mul] at h
    exact h

private lemma leastNonres_prime_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    (leastNonres p).Prime := by
  have hp2 : p ≠ 2 := by omega
  set m := leastNonres p
  have hm_spec := leastNonres_spec hp hp2
  have hm_j : jacobiSym (m : ℤ) p = -1 := leastNonres_jacobiSym_of_mod_four_eq_one hp h1
  have hm_ne1 : m ≠ 1 := by
    intro h
    rw [h] at hm_j
    simp at hm_j
  have hm_ge2 : 2 ≤ m := by omega
  refine Nat.prime_def_lt'.2 ⟨hm_ge2, ?_⟩
  intro d hd_ge2 hd_lt hd
  set e := m / d
  have hmul : d * e = m := Nat.mul_div_cancel' hd
  have he_pos : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with he0 | hpos
    · exfalso
      rw [he0, mul_zero] at hmul
      exact absurd hmul.symm (by omega)
    · exact hpos
  have he_lt : e < m := by nlinarith
  have hjd : jacobiSym (d : ℤ) p = 1 := jacobiSym_eq_one_of_lt_leastNonres hp h1 (by omega) hd_lt
  have hje : jacobiSym (e : ℤ) p = 1 := jacobiSym_eq_one_of_lt_leastNonres hp h1 he_pos he_lt
  have hjm : jacobiSym (m : ℤ) p = 1 := by
    rw [← hmul, Nat.cast_mul, jacobiSym.mul_left, hjd, hje, mul_one]
  rw [hm_j] at hjm
  norm_num at hjm

private lemma a205535_eq_leastNonres_sub_two {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1)
    (hm9 : 9 ≤ leastNonres p) :
    a205535 p = (leastNonres p : ℤ) - 2 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hneg1 : jacobiSym (-1) p = 1 := (jacobiSym_neg_one_of_mod_four hp hp2).2 h1
  set m := leastNonres p
  have hm_lt_p : m < p := (leastNonres_spec hp hp2).2.1
  have hm_j : jacobiSym (m : ℤ) p = -1 := leastNonres_jacobiSym_of_mod_four_eq_one hp h1
  have htest_hit : test p (m - 2) := by
    rw [test_iff_jacobiSym hp hp2]
    have hfac : ((↑(m - 2) : ℤ) ^ 2 - 4) = (↑(m - 4) : ℤ) * (m : ℤ) := by
      have h1' : (↑(m - 2) : ℤ) = (m : ℤ) - 2 := by omega
      have h2' : (↑(m - 4) : ℤ) = (m : ℤ) - 4 := by omega
      rw [h1', h2']; ring
    rw [hfac, jacobiSym.mul_left, hm_j]
    have hj4 : jacobiSym (↑(m - 4) : ℤ) p = 1 :=
      jacobiSym_eq_one_of_lt_leastNonres hp h1 (by omega) (by omega)
    rw [hj4, one_mul]
  have heq : a205535 p = (↑(m - 2) : ℤ) := by
    refine a205535_eq_of_find (by omega) htest_hit (fun y hlt hy_test => ?_)
    have hy_j : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := (test_iff_jacobiSym hp hp2 y).1 hy_test
    have hfac : ((y : ℤ) ^ 2 - 4) = ((y : ℤ) - 2) * (↑(y + 2) : ℤ) := by
      push_cast; ring
    rw [hfac, jacobiSym.mul_left] at hy_j
    have hj_add : jacobiSym (↑(y + 2) : ℤ) p = 1 :=
      jacobiSym_eq_one_of_lt_leastNonres hp h1 (by omega) (by omega)
    rw [hj_add, mul_one] at hy_j
    by_cases hy2 : y = 2
    · rw [hy2] at hy_j
      have h0 : jacobiSym (0 : ℤ) p = 0 := by
        have : Fact p.Prime := ⟨hp⟩
        rw [jacobiSym_prime]
        simp
      norm_num at hy_j
      rw [h0] at hy_j
      norm_num at hy_j
    · by_cases hlt2 : y < 2
      · have hrew : (y : ℤ) - 2 = (-1) * (↑(2 - y) : ℤ) := by omega
        rw [hrew, jacobiSym.mul_left, hneg1, one_mul] at hy_j
        have hj_sub : jacobiSym (↑(2 - y) : ℤ) p = 1 :=
          jacobiSym_eq_one_of_lt_leastNonres hp h1 (by omega) (by omega)
        rw [hj_sub] at hy_j
        norm_num at hy_j
      · have hrew : (y : ℤ) - 2 = (↑(y - 2) : ℤ) := by omega
        rw [hrew] at hy_j
        have hj_sub : jacobiSym (↑(y - 2) : ℤ) p = 1 :=
          jacobiSym_eq_one_of_lt_leastNonres hp h1 (by omega) (by omega)
        rw [hj_sub] at hy_j
        norm_num at hy_j
  rw [heq]
  omega

private lemma a205535_le_of_jacobiSym {p y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hyp : y ≤ p) (hj : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1) :
    a205535 p ≤ (y : ℤ) :=
  a205535_le_of_test hyp ((test_iff_jacobiSym hp hp2 y).2 hj)

private lemma a205535_le_six_of_leastNonres_lt_nine {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1)
    (hm : leastNonres p < 9) :
    a205535 p ≤ 6 := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : jacobiSym (-1) p = 1 := (jacobiSym_neg_one_of_mod_four hp hp2).2 h1
  have hm_prime := leastNonres_prime_of_mod_four_eq_one hp h1
  have hm_j := leastNonres_jacobiSym_of_mod_four_eq_one hp h1
  have hm_lt_p : leastNonres p < p := (leastNonres_spec hp hp2).2.1
  set m := leastNonres p
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by
    have hge2 : 2 ≤ m := hm_prime.two_le
    interval_cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hm_prime (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hm_prime (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hm_prime (by decide)
  rcases hm_cases with h2 | h3 | h5 | h7
  · by_cases hp5 : p = 5
    · subst hp5
      have hj : jacobiSym ((1 : ℕ) ^ 2 - 4 : ℤ) 5 = -1 := by
        rw [jacobiSym_eq_neg_one_iff_pow (by decide) (by decide)]
        decide
      exact le_trans (a205535_le_of_jacobiSym (by decide) (by decide) (by omega) hj) (by norm_num)
    · have hp7 : 6 ≤ p := by
        have := hp.two_le
        omega
      have hj : jacobiSym ((6 : ℕ) ^ 2 - 4 : ℤ) p = -1 := by
        have h32 : ((6 : ℕ) ^ 2 - 4 : ℤ) = (2 : ℤ) ^ 5 := by norm_num
        rw [h32, jacobiSym.pow_left]
        rw [h2] at hm_j
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, hm_j]
        norm_num
      exact a205535_le_of_jacobiSym hp hp2 hp7 hj
  · have hp1 : 1 ≤ p := by omega
    have hj : jacobiSym ((1 : ℕ) ^ 2 - 4 : ℤ) p = -1 := by
      have hrew : ((1 : ℕ) ^ 2 - 4 : ℤ) = (-1) * (3 : ℤ) := by norm_num
      rw [hrew, jacobiSym.mul_left, hneg1, one_mul]
      rw [h3] at hm_j
      simpa using hm_j
    exact le_trans (a205535_le_of_jacobiSym hp hp2 hp1 hj) (by norm_num)
  · have hp3 : 3 ≤ p := by omega
    have hj : jacobiSym ((3 : ℕ) ^ 2 - 4 : ℤ) p = -1 := by
      have hrew : ((3 : ℕ) ^ 2 - 4 : ℤ) = (5 : ℤ) := by norm_num
      rw [hrew]
      rw [h5] at hm_j
      simpa using hm_j
    exact le_trans (a205535_le_of_jacobiSym hp hp2 hp3 hj) (by norm_num)
  · have hp5 : 5 ≤ p := by omega
    have hj : jacobiSym ((5 : ℕ) ^ 2 - 4 : ℤ) p = -1 := by
      have hrew : ((5 : ℕ) ^ 2 - 4 : ℤ) = (3 : ℤ) * (7 : ℤ) := by norm_num
      rw [hrew, jacobiSym.mul_left]
      have hj3 : jacobiSym (3 : ℤ) p = 1 := by
        simpa using jacobiSym_eq_one_of_lt_leastNonres hp h1 (k := 3) (by omega) (by omega)
      rw [hj3, one_mul]
      rw [h7] at hm_j
      simpa using hm_j
    exact le_trans (a205535_le_of_jacobiSym hp hp2 hp5 hj) (by norm_num)

/-! ### Section 3: Kernel-checked Euler criterion prefix certificates for `p < 242` -/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    let h := powModAux fuel b (e / 2) m
    let sq := (h * h) % m
    if e % 2 = 1 then (sq * (b % m)) % m else sq

private lemma powModAux_eq : ∀ (fuel b e m : ℕ), e < 2 ^ fuel → powModAux fuel b e m = b ^ e % m
  | 0, b, e, m, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | fuel + 1, b, e, m, he => by
    unfold powModAux
    have hlt : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    rw [powModAux_eq fuel b (e / 2) m hlt]
    split_ifs with hodd
    · have heq : e / 2 + e / 2 + 1 = e := by omega
      calc ((b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m * (b % m)) % m
          = (b ^ (e / 2) * b ^ (e / 2) * b) % m := by
            simp only [Nat.mul_mod, Nat.mod_mod]
        _ = b ^ e % m := by rw [← pow_add, ← pow_succ, heq]
    · have heq : e / 2 + e / 2 = e := by omega
      calc (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m
          = (b ^ (e / 2) * b ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = b ^ e % m := by rw [← pow_add, heq]

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    ([2, 3, 5, 7, 11, 13].all fun d => decide (n ≤ d) || decide (n % d ≠ 0))

private lemma isPrimeSmall_iff {n : ℕ} (hn : n < 242) : isPrimeSmall n = true ↔ n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hfac_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hfac_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hfac_sq : n.minFac * n.minFac ≤ n := by
      have hle := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using hle
    have hfac_lt : n.minFac < 16 := by nlinarith
    have hfac_lt_n : n.minFac < n := by
      have : n.minFac ≠ n := fun h => hnp (h ▸ hfac_prime)
      exact lt_of_le_of_ne (Nat.minFac_le (by omega)) this
    have hmem : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 ∨
        n.minFac = 11 ∨ n.minFac = 13 := by
      have hge := hfac_prime.two_le
      set q := n.minFac
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hfac_prime (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hfac_prime (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact absurd hfac_prime (by decide)
      · exact absurd hfac_prime (by decide)
      · exact absurd hfac_prime (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact absurd hfac_prime (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact absurd hfac_prime (by decide)
      · exact absurd hfac_prime (by decide)
    have hres := hall n.minFac hmem
    rcases hres with hle | hndvd
    · omega
    · exact hndvd (Nat.mod_eq_zero_of_dvd hfac_dvd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases hle : n ≤ d
    · exact Or.inl hle
    · refine Or.inr ?_
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · rcases hd with h | h | h | h | h | h <;> omega
      · omega

private lemma prime_of_small {n : ℕ} (hn : n < 242) (h : isPrimeSmall n = true) : n.Prime :=
  (isPrimeSmall_iff hn).1 h

private lemma prime_241 : Nat.Prime 241 := prime_of_small (by omega) (by decide)

private def eulerNegOne (a : ℤ) (p : ℕ) : Bool :=
  decide (powModAux 8 (a.emod (p : ℤ)).toNat (p / 2) p = p - 1)

private lemma eulerNegOne_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp_lt : p < 242) (a : ℤ) :
    eulerNegOne a p = true ↔ jacobiSym a p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [jacobiSym_eq_neg_one_iff_pow hp hp2]
  simp only [eulerNegOne, decide_eq_true_eq]
  rw [powModAux_eq 8 _ (p / 2) p (by omega)]
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hmod_nonneg : 0 ≤ a.emod p := Int.emod_nonneg a (ne_of_gt hp_pos)
  set r : ℕ := (a.emod p).toNat
  have hr_cast : (r : ℤ) = a.emod p := Int.toNat_of_nonneg hmod_nonneg
  have ha_eq : (a : ZMod p) = (r : ZMod p) := by
    have h1 : ((a.emod p : ℤ) : ZMod p) = (a : ZMod p) := by
      have hdiv : (p : ℤ) * (a / (p : ℤ)) + a.emod p = a := Int.mul_ediv_add_emod a p
      have hcast := congrArg (Int.cast (R := ZMod p)) hdiv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, zero_add] at hcast
      exact hcast
    rw [← h1, ← hr_cast]
    simp
  rw [ha_eq]
  have hm1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    have hp1 : 1 ≤ p := hp.one_le
    rw [Nat.cast_sub hp1, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hm1]
  have hval : ((r ^ (p / 2) % p : ℕ) : ZMod p) = ((r : ZMod p) ^ (p / 2)) := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  constructor
  · intro h
    rw [← hval, h]
  · intro h
    have hlt1 : r ^ (p / 2) % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : p - 1 < p := by omega
    have hcast : ((r ^ (p / 2) % p : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [hval, h]
    have hvaleq := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hvaleq

private def hasULe (p bound : ℕ) : Bool :=
  (List.range (min p bound + 1)).any fun y => eulerNegOne ((y : ℤ) ^ 2 - 4) p

private def hasMLe (p bound : ℕ) : Bool :=
  (List.range (bound + 1)).any fun k =>
    decide (1 ≤ k) && (eulerNegOne (k : ℤ) p || eulerNegOne (-(k : ℤ)) p)

private lemma a205535_le_of_hasULe {p bound : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 242)
    (h : hasULe p bound = true) : a205535 p ≤ (bound : ℤ) := by
  simp only [hasULe, List.any_eq_true, List.mem_range] at h
  rcases h with ⟨y, hy, he⟩
  have hj : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := (eulerNegOne_iff hp hp2 hlt _).1 he
  have hyp : y ≤ p := by omega
  have hyb : y ≤ bound := by omega
  exact le_trans (a205535_le_of_jacobiSym hp hp2 hyp hj) (by exact_mod_cast hyb)

private lemma leastNonres_le_of_hasMLe {p bound : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 242)
    (h : hasMLe p bound = true) : leastNonres p ≤ bound := by
  simp only [hasMLe, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true] at h
  rcases h with ⟨k, hk, hk1, hje⟩
  have hmem : jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1 := by
    rcases hje with h1 | h2
    · exact Or.inl ((eulerNegOne_iff hp hp2 hlt _).1 h1)
    · exact Or.inr ((eulerNegOne_iff hp hp2 hlt _).1 h2)
  exact le_trans (Nat.sInf_le ⟨hk1, hmem⟩) (by omega)

private lemma a205535_eq_of_cert {p y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 242)
    (hyp : y ≤ p)
    (hhit : eulerNegOne ((y : ℤ) ^ 2 - 4) p = true)
    (hmiss : (List.range y).all (fun z => !eulerNegOne ((z : ℤ) ^ 2 - 4) p) = true) :
    a205535 p = (y : ℤ) := by
  have hj : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := (eulerNegOne_iff hp hp2 hlt _).1 hhit
  have ht : test p y := (test_iff_jacobiSym hp hp2 y).2 hj
  refine a205535_eq_of_find hyp ht (fun z hlt' htz => ?_)
  have hall := (List.all_eq_true.1 hmiss) z (List.mem_range.2 hlt')
  simp only [Bool.not_eq_true'] at hall
  have hj' := (test_iff_jacobiSym hp hp2 z).1 htz
  have he' := (eulerNegOne_iff hp hp2 hlt _).2 hj'
  rw [hall] at he'
  contradiction

private lemma leastNonres_eq_of_cert {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 242)
    (hk1 : 1 ≤ k)
    (hhit : (eulerNegOne (k : ℤ) p || eulerNegOne (-(k : ℤ)) p) = true)
    (hmiss : (List.range k).all (fun j =>
      decide (j = 0) || (!eulerNegOne (j : ℤ) p && !eulerNegOne (-(j : ℤ)) p)) = true) :
    leastNonres p = k := by
  have hmem : jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1 := by
    simp only [Bool.or_eq_true] at hhit
    rcases hhit with h1 | h2
    · exact Or.inl ((eulerNegOne_iff hp hp2 hlt _).1 h1)
    · exact Or.inr ((eulerNegOne_iff hp hp2 hlt _).1 h2)
  refine le_antisymm (Nat.sInf_le ⟨hk1, hmem⟩) ?_
  by_contra hlt'
  push Not at hlt'
  have hspec := leastNonres_spec hp hp2
  have hall := (List.all_eq_true.1 hmiss) (leastNonres p) (List.mem_range.2 hlt')
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at hall
  rcases hall with h0 | ⟨h1, h2⟩
  · omega
  · rcases hspec.2.2.1 with hj1 | hj2
    · have he := (eulerNegOne_iff hp hp2 hlt _).2 hj1
      rw [h1] at he; contradiction
    · have he := (eulerNegOne_iff hp hp2 hlt _).2 hj2
      rw [h2] at he; contradiction

private lemma a205535_13 : a205535 13 = 3 :=
  a205535_eq_of_cert (y := 3) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma a205535_61 : a205535 61 = 5 :=
  a205535_eq_of_cert (y := 5) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma a205535_109 : a205535 109 = 6 :=
  a205535_eq_of_cert (y := 6) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma leastNonres_3 : leastNonres 3 = 1 :=
  leastNonres_eq_of_cert (k := 1) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma leastNonres_5 : leastNonres 5 = 2 :=
  leastNonres_eq_of_cert (k := 2) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma leastNonres_17 : leastNonres 17 = 3 :=
  leastNonres_eq_of_cert (k := 3) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma leastNonres_73 : leastNonres 73 = 5 :=
  leastNonres_eq_of_cert (k := 5) (prime_of_small (by omega) (by decide)) (by decide)
    (by omega) (by omega) (by decide) (by decide)

private lemma leastNonres_241 : leastNonres 241 = 7 :=
  leastNonres_eq_of_cert (k := 7) prime_241 (by decide)
    (by omega) (by omega) (by decide) (by decide)

private def checkUAt (p : ℕ) : Bool :=
  !isPrimeSmall p ||
    ((!decide (2 < p ∧ p < 13) || hasULe p 1) &&
     (!decide (13 < p ∧ p < 61) || hasULe p 3) &&
     (!decide (61 < p ∧ p < 109) || hasULe p 5) &&
     (!decide (109 < p) || hasULe p 6))

private def checkMAt (p : ℕ) : Bool :=
  !isPrimeSmall p ||
    ((!decide (5 < p ∧ p < 17) || hasMLe p 2) &&
     (!decide (17 < p ∧ p < 73) || hasMLe p 3) &&
     (!decide (73 < p ∧ p < 241) || hasMLe p 5))

private def checkRange (f : ℕ → Bool) (start len : ℕ) : Bool :=
  (List.range len).all fun i => f (start + i)

private lemma checkU_lt_242 {p : ℕ} (hlt : p < 242) : checkUAt p = true := by
  have h0 : checkRange checkUAt 0 41 = true := by decide
  have h1 : checkRange checkUAt 41 41 = true := by decide
  have h2 : checkRange checkUAt 82 41 = true := by decide
  have h3 : checkRange checkUAt 123 41 = true := by decide
  have h4 : checkRange checkUAt 164 41 = true := by decide
  have h5 : checkRange checkUAt 205 41 = true := by decide
  have huse : ∀ s, checkRange checkUAt s 41 = true → s ≤ p → p < s + 41 → checkUAt p = true := by
    intro s hs hlo hhi
    have := List.all_eq_true.1 hs (p - s) (List.mem_range.2 (by omega))
    rwa [show s + (p - s) = p by omega] at this
  by_cases c0 : p < 41
  · exact huse 0 h0 (by omega) c0
  · by_cases c1 : p < 82
    · exact huse 41 h1 (by omega) c1
    · by_cases c2 : p < 123
      · exact huse 82 h2 (by omega) c2
      · by_cases c3 : p < 164
        · exact huse 123 h3 (by omega) c3
        · by_cases c4 : p < 205
          · exact huse 164 h4 (by omega) c4
          · exact huse 205 h5 (by omega) (by omega)

private lemma checkM_lt_242 {p : ℕ} (hlt : p < 242) : checkMAt p = true := by
  have h0 : checkRange checkMAt 0 41 = true := by decide
  have h1 : checkRange checkMAt 41 41 = true := by decide
  have h2 : checkRange checkMAt 82 41 = true := by decide
  have h3 : checkRange checkMAt 123 41 = true := by decide
  have h4 : checkRange checkMAt 164 41 = true := by decide
  have h5 : checkRange checkMAt 205 41 = true := by decide
  have huse : ∀ s, checkRange checkMAt s 41 = true → s ≤ p → p < s + 41 → checkMAt p = true := by
    intro s hs hlo hhi
    have := List.all_eq_true.1 hs (p - s) (List.mem_range.2 (by omega))
    rwa [show s + (p - s) = p by omega] at this
  by_cases c0 : p < 41
  · exact huse 0 h0 (by omega) c0
  · by_cases c1 : p < 82
    · exact huse 41 h1 (by omega) c1
    · by_cases c2 : p < 123
      · exact huse 82 h2 (by omega) c2
      · by_cases c3 : p < 164
        · exact huse 123 h3 (by omega) c3
        · by_cases c4 : p < 205
          · exact huse 164 h4 (by omega) c4
          · exact huse 205 h5 (by omega) (by omega)

private lemma a205535_prefix_bounds {p : ℕ} (hp : p.Prime) (hlt : p < 242) :
    (2 < p ∧ p < 13 → a205535 p ≤ 1) ∧
    (13 < p ∧ p < 61 → a205535 p ≤ 3) ∧
    (61 < p ∧ p < 109 → a205535 p ≤ 5) ∧
    (109 < p → a205535 p ≤ 6) := by
  have h := checkU_lt_242 hlt
  have hps : isPrimeSmall p = true := (isPrimeSmall_iff hlt).2 hp
  simp only [checkUAt, hps, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    exact a205535_le_of_hasULe hp (by omega) hlt (h1.resolve_left (not_not.2 hc))
  · intro hc
    exact a205535_le_of_hasULe hp (by omega) hlt (h2.resolve_left (not_not.2 hc))
  · intro hc
    exact a205535_le_of_hasULe hp (by omega) hlt (h3.resolve_left (not_not.2 hc))
  · intro hc
    exact a205535_le_of_hasULe hp (by omega) hlt (h4.resolve_left (not_not.2 hc))

private lemma leastNonres_prefix_bounds {p : ℕ} (hp : p.Prime) (hlt : p < 242) :
    (5 < p ∧ p < 17 → leastNonres p ≤ 2) ∧
    (17 < p ∧ p < 73 → leastNonres p ≤ 3) ∧
    (73 < p ∧ p < 241 → leastNonres p ≤ 5) := by
  have h := checkM_lt_242 hlt
  have hps : isPrimeSmall p = true := (isPrimeSmall_iff hlt).2 hp
  simp only [checkMAt, hps, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    exact leastNonres_le_of_hasMLe hp (by omega) hlt (h1.resolve_left (not_not.2 hc))
  · intro hc
    exact leastNonres_le_of_hasMLe hp (by omega) hlt (h2.resolve_left (not_not.2 hc))
  · intro hc
    exact leastNonres_le_of_hasMLe hp (by omega) hlt (h3.resolve_left (not_not.2 hc))

private lemma isRecord_lt_242 {n : ℕ} (hn : n < 242) :
    IsRecord n ↔ n = 2 ∨ n = 13 ∨ n = 61 ∨ n = 109 := by
  constructor
  · rintro ⟨hp, hrec⟩
    have hb := a205535_prefix_bounds hp hn
    by_cases h2 : n = 2
    · exact Or.inl h2
    · have hgt2 : 2 < n := lt_of_le_of_ne hp.two_le (Ne.symm h2)
      by_cases h13 : n < 13
      · exfalso
        have hlt := hrec 2 (by decide) hgt2
        have hle := hb.1 ⟨hgt2, h13⟩
        rw [a205535_two] at hlt
        omega
      · by_cases heq13 : n = 13
        · exact Or.inr (Or.inl heq13)
        · have hgt13 : 13 < n := by omega
          by_cases h61 : n < 61
          · exfalso
            have hlt := hrec 13 (prime_of_small (by omega) (by decide)) hgt13
            have hle := hb.2.1 ⟨hgt13, h61⟩
            rw [a205535_13] at hlt
            omega
          · by_cases heq61 : n = 61
            · exact Or.inr (Or.inr (Or.inl heq61))
            · have hgt61 : 61 < n := by omega
              by_cases h109 : n < 109
              · exfalso
                have hlt := hrec 61 (prime_of_small (by omega) (by decide)) hgt61
                have hle := hb.2.2.1 ⟨hgt61, h109⟩
                rw [a205535_61] at hlt
                omega
              · by_cases heq109 : n = 109
                · exact Or.inr (Or.inr (Or.inr heq109))
                · exfalso
                  have hgt109 : 109 < n := by omega
                  have hlt := hrec 109 (prime_of_small (by omega) (by decide)) hgt109
                  have hle := hb.2.2.2 hgt109
                  rw [a205535_109] at hlt
                  omega
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by decide, fun q hq hlt => absurd hq.two_le (by omega)⟩
    · refine ⟨prime_of_small (by omega) (by decide), fun q hq hlt => ?_⟩
      rw [a205535_13]
      by_cases hq2 : q = 2
      · subst hq2; rw [a205535_two]; norm_num
      · have hle := (a205535_prefix_bounds hq (by omega)).1
          ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2), hlt⟩
        omega
    · refine ⟨prime_of_small (by omega) (by decide), fun q hq hlt => ?_⟩
      rw [a205535_61]
      have hb := a205535_prefix_bounds hq (by omega)
      by_cases hq2 : q = 2
      · subst hq2; rw [a205535_two]; norm_num
      · by_cases hq13 : q < 13
        · have := hb.1 ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2), hq13⟩; omega
        · by_cases heq13 : q = 13
          · subst heq13; rw [a205535_13]; norm_num
          · have := hb.2.1 ⟨by omega, hlt⟩; omega
    · refine ⟨prime_of_small (by omega) (by decide), fun q hq hlt => ?_⟩
      rw [a205535_109]
      have hb := a205535_prefix_bounds hq (by omega)
      by_cases hq2 : q = 2
      · subst hq2; rw [a205535_two]; norm_num
      · by_cases hq13 : q < 13
        · have := hb.1 ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2), hq13⟩; omega
        · by_cases heq13 : q = 13
          · subst heq13; rw [a205535_13]; norm_num
          · by_cases hq61 : q < 61
            · have := hb.2.1 ⟨by omega, hq61⟩; omega
            · by_cases heq61 : q = 61
              · subst heq61; rw [a205535_61]; norm_num
              · have := hb.2.2.1 ⟨by omega, hlt⟩; omega

private lemma isA102295_lt_242 {n : ℕ} (hn : n < 242) :
    IsA102295 n ↔ n = 3 ∨ n = 5 ∨ n = 17 ∨ n = 73 ∨ n = 241 := by
  constructor
  · rintro ⟨hp, hn2, hrec⟩
    have hb := leastNonres_prefix_bounds hp hn
    have hge3 : 3 ≤ n := by have := hp.two_le; omega
    by_cases h3 : n = 3
    · exact Or.inl h3
    · by_cases h5 : n = 5
      · exact Or.inr (Or.inl h5)
      · have hgt5 : 5 < n := by
          have : n ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
        by_cases h17 : n < 17
        · exfalso
          have hlt := hrec 5 (by decide) (by decide) hgt5
          have hle := hb.1 ⟨hgt5, h17⟩
          rw [leastNonres_5] at hlt
          omega
        · by_cases heq17 : n = 17
          · exact Or.inr (Or.inr (Or.inl heq17))
          · have hgt17 : 17 < n := by omega
            by_cases h73 : n < 73
            · exfalso
              have hlt := hrec 17 (prime_of_small (by omega) (by decide)) (by decide) hgt17
              have hle := hb.2.1 ⟨hgt17, h73⟩
              rw [leastNonres_17] at hlt
              omega
            · by_cases heq73 : n = 73
              · exact Or.inr (Or.inr (Or.inr (Or.inl heq73)))
              · have hgt73 : 73 < n := by omega
                by_cases h241 : n < 241
                · exfalso
                  have hlt := hrec 73 (prime_of_small (by omega) (by decide)) (by decide) hgt73
                  have hle := hb.2.2 ⟨hgt73, h241⟩
                  rw [leastNonres_73] at hlt
                  omega
                · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by decide, by decide, fun q hq hq2 hlt => absurd hq.two_le (by omega)⟩
    · refine ⟨by decide, by decide, fun q hq hq2 hlt => ?_⟩
      have hq3 : q = 3 := by
        have := hq.two_le
        have : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
        omega
      subst hq3
      rw [leastNonres_3, leastNonres_5]
      omega
    · refine ⟨prime_of_small (by omega) (by decide), by decide, fun q hq hq2 hlt => ?_⟩
      rw [leastNonres_17]
      have hb := leastNonres_prefix_bounds hq (by omega)
      by_cases hq3 : q = 3
      · subst hq3; rw [leastNonres_3]; omega
      · by_cases hq5 : q = 5
        · subst hq5; rw [leastNonres_5]; omega
        · have hgt5 : 5 < q := by
            have := hq.two_le
            have : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
            omega
          have := hb.1 ⟨hgt5, hlt⟩; omega
    · refine ⟨prime_of_small (by omega) (by decide), by decide, fun q hq hq2 hlt => ?_⟩
      rw [leastNonres_73]
      have hb := leastNonres_prefix_bounds hq (by omega)
      by_cases hq3 : q = 3
      · subst hq3; rw [leastNonres_3]; omega
      · by_cases hq5 : q = 5
        · subst hq5; rw [leastNonres_5]; omega
        · have hgt5 : 5 < q := by
            have := hq.two_le
            have : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
            omega
          by_cases hq17 : q < 17
          · have := hb.1 ⟨hgt5, hq17⟩; omega
          · by_cases heq17 : q = 17
            · subst heq17; rw [leastNonres_17]; omega
            · have := hb.2.1 ⟨by omega, hlt⟩; omega
    · refine ⟨prime_241, by decide, fun q hq hq2 hlt => ?_⟩
      rw [leastNonres_241]
      have hb := leastNonres_prefix_bounds hq (by omega)
      by_cases hq3 : q = 3
      · subst hq3; rw [leastNonres_3]; omega
      · by_cases hq5 : q = 5
        · subst hq5; rw [leastNonres_5]; omega
        · have hgt5 : 5 < q := by
            have := hq.two_le
            have : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
            omega
          by_cases hq17 : q < 17
          · have := hb.1 ⟨hgt5, hq17⟩; omega
          · by_cases heq17 : q = 17
            · subst heq17; rw [leastNonres_17]; omega
            · by_cases hq73 : q < 73
              · have := hb.2.1 ⟨by omega, hq73⟩; omega
              · by_cases heq73 : q = 73
                · subst heq73; rw [leastNonres_73]; omega
                · have := hb.2.2 ⟨by omega, hlt⟩; omega

/-! ### Section 4: Tail agreement for `242 ≤ p` -/

private lemma isRecord_iff_isA102295_of_ge {p : ℕ} (hp242 : 242 ≤ p) :
    IsRecord p ↔ IsA102295 p := by
  constructor
  · rintro ⟨hp, hrec⟩
    have hp2 : p ≠ 2 := by omega
    have hgt6 : 6 < a205535 p := by
      have h := hrec 109 (prime_of_small (by omega) (by decide)) (by omega)
      rwa [a205535_109] at h
    have hp_mod4 : p % 4 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hmod with h1 | h3
        · exact h1
        · exfalso
          rw [a205535_eq_zero_of_mod_four_eq_three hp h3] at hgt6
          omega
    have hm9 : 9 ≤ leastNonres p := by
      by_contra hlt
      push Not at hlt
      have := a205535_le_six_of_leastNonres_lt_nine hp hp_mod4 hlt
      omega
    have ha_eq : a205535 p = (leastNonres p : ℤ) - 2 :=
      a205535_eq_leastNonres_sub_two hp hp_mod4 hm9
    refine ⟨hp, hp2, fun q hq hq2 hqp => ?_⟩
    by_cases hqm9 : leastNonres q < 9
    · omega
    · push Not at hqm9
      have hq_mod4 : q % 4 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hq2
        · have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases hmod with h1 | h3
          · exact h1
          · exfalso
            rw [leastNonres_eq_one_of_mod_four_eq_three hq h3] at hqm9
            omega
      have hqa : a205535 q = (leastNonres q : ℤ) - 2 :=
        a205535_eq_leastNonres_sub_two hq hq_mod4 hqm9
      have hlt := hrec q hq hqp
      rw [hqa, ha_eq] at hlt
      omega
  · rintro ⟨hp, hp2, hrec⟩
    have hgt7 : 7 < leastNonres p := by
      have h := hrec 241 prime_241 (by decide) (by omega)
      rwa [leastNonres_241] at h
    have hp_mod4 : p % 4 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hmod with h1 | h3
        · exact h1
        · exfalso
          rw [leastNonres_eq_one_of_mod_four_eq_three hp h3] at hgt7
          omega
    have hm_prime := leastNonres_prime_of_mod_four_eq_one hp hp_mod4
    have hm9 : 9 ≤ leastNonres p := by
      have hne8 : leastNonres p ≠ 8 := fun h => by
        rw [h] at hm_prime; exact absurd hm_prime (by decide)
      omega
    have ha_eq : a205535 p = (leastNonres p : ℤ) - 2 :=
      a205535_eq_leastNonres_sub_two hp hp_mod4 hm9
    refine ⟨hp, fun q hq hqp => ?_⟩
    by_cases hq2 : q = 2
    · subst hq2
      rw [a205535_two, ha_eq]
      omega
    · rcases hq.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hq2
      · have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases hmod with h1 | h3
        · by_cases hqm9 : leastNonres q < 9
          · have hle := a205535_le_six_of_leastNonres_lt_nine hq h1 hqm9
            rw [ha_eq]
            omega
          · push Not at hqm9
            have hqa := a205535_eq_leastNonres_sub_two hq h1 hqm9
            have hlt := hrec q hq hq2 hqp
            rw [hqa, ha_eq]
            omega
        · rw [a205535_eq_zero_of_mod_four_eq_three hq h3, ha_eq]
          omega

/-! ### Section 5: General `Nat.nth` tail-shift lemma and main theorem -/

section TailShift
open Classical

private lemma count_tail_shift {P Q : ℕ → Prop} (N a b : ℕ)
    (h_tail : ∀ n, N ≤ n → (P n ↔ Q n))
    (hPa : Nat.count P N = a)
    (hQb : Nat.count Q N = b) :
    ∀ m, N ≤ m → Nat.count P m + b = Nat.count Q m + a := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rw [hPa, hQb]; omega
  | succ m hm ih =>
    rw [Nat.count_succ, Nat.count_succ]
    have hiff := h_tail m hm
    by_cases hPm : P m
    · have hQm : Q m := hiff.1 hPm
      simp [hPm, hQm]
      omega
    · have hQm : ¬ Q m := fun h => hPm (hiff.2 h)
      simp [hPm, hQm]
      omega

private lemma infinite_iff_of_eq_on_tail {P Q : ℕ → Prop} (N : ℕ)
    (h_tail : ∀ n, N ≤ n → (P n ↔ Q n)) :
    (Set.ofPred P).Infinite ↔ (Set.ofPred Q).Infinite := by
  constructor
  · intro hinf
    rw [Set.infinite_iff_exists_gt] at hinf ⊢
    intro k
    obtain ⟨n, hPn, hgt⟩ := hinf (max k N)
    exact ⟨n, (h_tail n (le_trans (le_max_right k N) hgt.le)).1 hPn,
      lt_of_le_of_lt (le_max_left k N) hgt⟩
  · intro hinf
    rw [Set.infinite_iff_exists_gt] at hinf ⊢
    intro k
    obtain ⟨n, hQn, hgt⟩ := hinf (max k N)
    exact ⟨n, (h_tail n (le_trans (le_max_right k N) hgt.le)).2 hQn,
      lt_of_le_of_lt (le_max_left k N) hgt⟩

private lemma nth_shift_of_eq_on_tail {P Q : ℕ → Prop} (N a b : ℕ)
    (h_tail : ∀ n, N ≤ n → (P n ↔ Q n))
    (hPa : Nat.count P N = a)
    (hQb : Nat.count Q N = b) :
    ∀ j : ℕ, Nat.nth P (a + j) = Nat.nth Q (b + j) := by
  intro j
  have hcount := count_tail_shift N a b h_tail hPa hQb
  by_cases hinf : (Set.ofPred P).Infinite
  · set x := Nat.nth P (a + j)
    have hPx : P x := Nat.nth_mem_of_infinite hinf (a + j)
    have hcx : Nat.count P x = a + j := Nat.count_nth_of_infinite hinf (a + j)
    have hxN : N ≤ x := by
      by_contra hlt
      push Not at hlt
      have h1 : Nat.count P x + 1 ≤ Nat.count P N := by
        have hsucc : Nat.count P (x + 1) ≤ Nat.count P N := Nat.count_monotone P hlt
        rw [Nat.count_succ, if_pos hPx] at hsucc
        exact hsucc
      omega
    have hQx : Q x := (h_tail x hxN).1 hPx
    have hcQx : Nat.count Q x = b + j := by
      have := hcount x hxN
      omega
    rw [← hcQx, Nat.nth_count hQx]
  · have hfinP : (Set.ofPred P).Finite := Set.not_infinite.1 hinf
    have hfinQ : (Set.ofPred Q).Finite :=
      Set.not_infinite.1 (mt (infinite_iff_of_eq_on_tail N h_tail).2 hinf)
    obtain ⟨M, hMP⟩ := hfinP.bddAbove
    obtain ⟨M', hMQ⟩ := hfinQ.bddAbove
    set B := max N (max (M + 1) (M' + 1))
    have hPB : ∀ n, P n → n < B := fun n hn => by
      have : n ≤ M := hMP hn
      omega
    have hQB : ∀ n, Q n → n < B := fun n hn => by
      have : n ≤ M' := hMQ hn
      omega
    have hcardP : hfinP.toFinset.card = Nat.count P B := by
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext n
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨hPB n h, h⟩, fun h => h.2⟩
    have hcardQ : hfinQ.toFinset.card = Nat.count Q B := by
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext n
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨hQB n h, h⟩, fun h => h.2⟩
    have hcard_rel : hfinP.toFinset.card + b = hfinQ.toFinset.card + a := by
      rw [hcardP, hcardQ]
      exact hcount B (le_max_left _ _)
    by_cases hlt : a + j < hfinP.toFinset.card
    · set x := Nat.nth P (a + j)
      have hPx : P x := Nat.nth_mem_of_lt_card hfinP hlt
      have hcx : Nat.count P x = a + j := Nat.count_nth_of_lt_card_finite hfinP hlt
      have hxN : N ≤ x := by
        by_contra hltN
        push Not at hltN
        have h1 : Nat.count P x + 1 ≤ Nat.count P N := by
          have hsucc : Nat.count P (x + 1) ≤ Nat.count P N := Nat.count_monotone P hltN
          rw [Nat.count_succ, if_pos hPx] at hsucc
          exact hsucc
        omega
      have hQx : Q x := (h_tail x hxN).1 hPx
      have hcQx : Nat.count Q x = b + j := by
        have := hcount x hxN
        omega
      rw [← hcQx, Nat.nth_count hQx]
    · have hgeP : hfinP.toFinset.card ≤ a + j := not_lt.1 hlt
      have hgeQ : hfinQ.toFinset.card ≤ b + j := by omega
      rw [Nat.nth_of_card_le hfinP hgeP, Nat.nth_of_card_le hfinQ hgeQ]

private lemma count_isRecord_242 : Nat.count IsRecord 242 = 4 := by
  rw [Nat.count_eq_card_filter_range]
  have hEq : (Finset.range 242).filter IsRecord = {2, 13, 61, 109} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hr⟩
      exact (isRecord_lt_242 hn).1 hr
    · rintro (rfl | rfl | rfl | rfl) <;>
        exact ⟨by omega, (isRecord_lt_242 (by omega)).2 (by omega)⟩
  rw [hEq]
  decide

private lemma count_isA102295_242 : Nat.count IsA102295 242 = 5 := by
  rw [Nat.count_eq_card_filter_range]
  have hEq : (Finset.range 242).filter IsA102295 = {3, 5, 17, 73, 241} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hr⟩
      exact (isA102295_lt_242 hn).1 hr
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by omega, (isA102295_lt_242 (by omega)).2 (by omega)⟩
  rw [hEq]
  decide

end TailShift

end OEISA205532Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a205532.main := by
  intro k hk
  have hshift := OEISA205532Proof.nth_shift_of_eq_on_tail 242 4 5
    (fun _ hn => OEISA205532Proof.isRecord_iff_isA102295_of_ge hn)
    OEISA205532Proof.count_isRecord_242
    OEISA205532Proof.count_isA102295_242
    (k - 4)
  have h1 : 4 + (k - 4) = k := by omega
  have h2 : 5 + (k - 4) = k + 1 := by omega
  rw [h1, h2] at hshift
  exact hshift
