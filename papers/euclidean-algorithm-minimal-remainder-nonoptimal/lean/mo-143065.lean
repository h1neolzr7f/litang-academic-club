import OMAStatements.S_mo_143065

namespace OMA.P_mo_143065

open OMA.S_mo_143065

private def toO (p : ℤ × ℤ) : O := ⟨p.1, p.2⟩
private def ofO (z : O) : ℤ × ℤ := (z.re, z.im)

private def pNorm (p : ℤ × ℤ) : ℤ := p.1 * p.1 + p.1 * p.2 + 3 * p.2 * p.2
private def pMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - 3 * u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)
private def pSub (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 - v.1, u.2 - v.2)
private def pConj (u : ℤ × ℤ) : ℤ × ℤ := (u.1 + u.2, -u.2)

private lemma N_eq (z : O) : N z = z.re * z.re + z.re * z.im + 3 * z.im * z.im := by
  dsimp [N, QuadraticAlgebra.norm]
  ring

private lemma N_toO (p : ℤ × ℤ) : N (toO p) = pNorm p := by
  simp [N_eq, toO, pNorm]

private lemma pNorm_ofO (z : O) : pNorm (ofO z) = N z := by
  simp [pNorm, ofO, N_eq]

private lemma toO_mul (u v : ℤ × ℤ) : toO (pMul u v) = toO u * toO v := by
  ext
  · simp [toO, pMul]; try ring
  · simp [toO, pMul]; try ring

private lemma toO_sub (u v : ℤ × ℤ) : toO (pSub u v) = toO u - toO v := by
  ext
  · simp [toO, pSub]
  · simp [toO, pSub]

private lemma toO_zero : toO (0, 0) = 0 := by
  ext <;> rfl

private lemma toO_ofO (z : O) : toO (ofO z) = z := by
  cases z
  rfl

private lemma ofO_toO (p : ℤ × ℤ) : ofO (toO p) = p := by
  cases p
  rfl

private lemma toO_ne_zero {p : ℤ × ℤ} (h : p ≠ (0, 0)) : toO p ≠ 0 := by
  intro h0
  apply h
  rcases p with ⟨x, y⟩
  have h1 : x = 0 := congrArg QuadraticAlgebra.re h0
  have h2 : y = 0 := congrArg QuadraticAlgebra.im h0
  simp [h1, h2]

private lemma N_mul (u v : O) : N (u * v) = N u * N v := by
  simp [N_eq]
  ring

private lemma N_nonneg (z : O) : 0 ≤ N z := by
  rw [N_eq]
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

private lemma N_eq_zero (z : O) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [N_eq] at h
    have h1 : (2 * z.re + z.im) ^ 2 + 11 * z.im ^ 2 = 0 := by linarith
    have hz_im : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hz_re : z.re = 0 := by nlinarith
    ext
    · exact hz_re
    · exact hz_im
  · rintro rfl
    simp [N_eq]

private lemma isDomain_O : IsDomain O := by
  have : Nontrivial O := ⟨⟨0, 1, by
    intro h
    have h1 : (0 : ℤ) = 1 := congrArg QuadraticAlgebra.re h
    omega⟩⟩
  have : NoZeroDivisors O := ⟨fun {a b} hab => by
    have h0 : N a * N b = 0 := by rw [← N_mul, hab, (N_eq_zero 0).2 rfl]
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact Or.inl ((N_eq_zero a).1 ha)
    · exact Or.inr ((N_eq_zero b).1 hb)⟩
  exact NoZeroDivisors.to_isDomain O

private lemma mul_conj_eq (b : O) :
    b * toO (pConj (ofO b)) = ⟨N b, 0⟩ := by
  ext <;> simp [toO, pConj, ofO, N_eq] <;> ring

private lemma N_conj (b : O) : N (toO (pConj (ofO b))) = N b := by
  simp [N_eq, toO, pConj, ofO]
  ring

private lemma euclid_div (a b : O) (hb : b ≠ 0) :
    ∃ q r : O, a = q * b + r ∧ N r < N b := by
  have hd_pos : 0 < N b := lt_of_le_of_ne (N_nonneg b) (Ne.symm (mt (N_eq_zero b).1 hb))
  set d := N b
  set c := a * toO (pConj (ofO b))
  set q2 := (2 * c.im + d) / (2 * d)
  set s := c.im - q2 * d
  set q1 := (2 * c.re + s + d) / (2 * d)
  set q : O := ⟨q1, q2⟩
  set r : O := a - q * b
  refine ⟨q, r, by ring, ?_⟩
  have h2d : 0 < 2 * d := by omega
  have hrem2_nn : 0 ≤ (2 * c.im + d) % (2 * d) := Int.emod_nonneg _ (by omega)
  have hrem2_lt : (2 * c.im + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
  have hdiv2 : 2 * d * q2 + (2 * c.im + d) % (2 * d) = 2 * c.im + d := Int.mul_ediv_add_emod _ _
  have hs_eq : 2 * s = (2 * c.im + d) % (2 * d) - d := by dsimp [s]; linarith
  have hs_lo : -d ≤ 2 * s := by linarith
  have hs_hi : 2 * s ≤ d := by linarith
  have hrem1_nn : 0 ≤ (2 * c.re + s + d) % (2 * d) := Int.emod_nonneg _ (by omega)
  have hrem1_lt : (2 * c.re + s + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
  have hdiv1 : 2 * d * q1 + (2 * c.re + s + d) % (2 * d) = 2 * c.re + s + d :=
    Int.mul_ediv_add_emod _ _
  set t := 2 * (c.re - q1 * d) + s
  have ht_eq : t = (2 * c.re + s + d) % (2 * d) - d := by dsimp [t]; linarith
  have ht_lo : -d ≤ t := by linarith
  have ht_hi : t ≤ d := by linarith
  have hrc : r * toO (pConj (ofO b)) = ⟨c.re - q1 * d, s⟩ := by
    have hmul : r * toO (pConj (ofO b)) = c - q * ⟨d, 0⟩ := by
      dsimp [r, c]
      rw [sub_mul, mul_assoc, mul_conj_eq]
    rw [hmul]
    ext <;> simp [q, s]
  have hNrc : N r * d = N ⟨c.re - q1 * d, s⟩ := by
    calc N r * d = N r * N (toO (pConj (ofO b))) := by rw [N_conj]
      _ = N (r * toO (pConj (ofO b))) := (N_mul _ _).symm
      _ = N ⟨c.re - q1 * d, s⟩ := by rw [hrc]
  have h4N : 4 * N ⟨c.re - q1 * d, s⟩ = t ^ 2 + 11 * s ^ 2 := by
    simp [N_eq, t]
    ring
  have hs2 : 4 * s ^ 2 ≤ d ^ 2 := by nlinarith
  have ht2 : t ^ 2 ≤ d ^ 2 := by nlinarith
  have hNr_d : N r * d < d * d := by nlinarith
  nlinarith

private def candQs (a b : ℤ × ℤ) : List (ℤ × ℤ) :=
  let d := pNorm b
  let c := pMul a (pConj b)
  let q2₀ := c.2 / d
  [q2₀, q2₀ + 1].flatMap fun q2 =>
    let s := c.2 - q2 * d
    let q1₀ := (2 * c.1 + s) / (2 * d)
    [(q1₀, q2), (q1₀ + 1, q2)]

private def pRems (a b : ℤ × ℤ) : List (ℤ × ℤ) :=
  ((candQs a b).map fun q => pSub a (pMul q b)).filter fun r => decide (pNorm r < pNorm b)

private def pGreedyRems (a b : ℤ × ℤ) : List (ℤ × ℤ) :=
  let rs := pRems a b
  rs.filter fun r => rs.all fun r' => decide (pNorm r ≤ pNorm r')

private lemma mem_pRems_isRem {a b r : ℤ × ℤ} (h : r ∈ pRems a b) :
    IsRem (toO a) (toO b) (toO r) := by
  simp only [pRems, List.mem_filter, List.mem_map, decide_eq_true_eq] at h
  rcases h with ⟨⟨q, _, hq⟩, hlt⟩
  refine ⟨⟨toO q, ?_⟩, ?_⟩
  · rw [← hq, toO_sub, toO_mul]
    ring
  · simpa [N_toO] using hlt

private lemma isRem_mem_pRems {a b : ℤ × ℤ} (hb : b ≠ (0, 0)) {r : O}
    (hr : IsRem (toO a) (toO b) r) : ofO r ∈ pRems a b := by
  rcases hr with ⟨⟨q, hq⟩, hlt⟩
  have hbO : toO b ≠ 0 := toO_ne_zero hb
  have hd_pos : 0 < pNorm b := by
    rw [← N_toO]
    exact lt_of_le_of_ne (N_nonneg _) (Ne.symm (mt (N_eq_zero _).1 hbO))
  set d := pNorm b
  set c := pMul a (pConj b)
  have hrc : r * toO (pConj b) = ⟨c.1 - q.re * d, c.2 - q.im * d⟩ := by
    have hr_eq : r = toO a - q * toO b := by linear_combination -hq
    have hmul : r * toO (pConj b) = toO a * toO (pConj b) - q * (toO b * toO (pConj b)) := by
      rw [hr_eq, sub_mul, mul_assoc]
    have hbc : toO b * toO (pConj b) = ⟨d, 0⟩ := by
      simpa [ofO_toO, N_toO, d] using mul_conj_eq (toO b)
    rw [hmul, hbc, ← toO_mul]
    ext <;> simp [toO, c]
  have hNrc : N r * d = N ⟨c.1 - q.re * d, c.2 - q.im * d⟩ := by
    have hnc : N (toO (pConj b)) = d := by
      simpa [ofO_toO, N_toO, d] using N_conj (toO b)
    calc N r * d = N r * N (toO (pConj b)) := by rw [hnc]
      _ = N (r * toO (pConj b)) := (N_mul _ _).symm
      _ = N ⟨c.1 - q.re * d, c.2 - q.im * d⟩ := by rw [hrc]
  have hNrc_lt : N ⟨c.1 - q.re * d, c.2 - q.im * d⟩ < d * d := by
    rw [← hNrc]
    have hlt' : N r < d := by simpa [N_toO, d] using hlt
    nlinarith
  have h4 : (2 * (c.1 - q.re * d) + (c.2 - q.im * d)) ^ 2 + 11 * (c.2 - q.im * d) ^ 2 < 4 * d ^ 2 := by
    have h4eq : 4 * N ⟨c.1 - q.re * d, c.2 - q.im * d⟩ =
        (2 * (c.1 - q.re * d) + (c.2 - q.im * d)) ^ 2 + 11 * (c.2 - q.im * d) ^ 2 := by
      simp [N_eq]; ring
    linarith
  have hy_bd : -d < c.2 - q.im * d ∧ c.2 - q.im * d < d := by
    have h11 : 11 * (c.2 - q.im * d) ^ 2 < 4 * d ^ 2 := by
      nlinarith [sq_nonneg (2 * (c.1 - q.re * d) + (c.2 - q.im * d))]
    constructor <;> nlinarith
  have hrem2_nn : 0 ≤ c.2 % d := Int.emod_nonneg _ (by omega)
  have hrem2_lt : c.2 % d < d := Int.emod_lt_of_pos _ hd_pos
  have hdiv2 : d * (c.2 / d) + c.2 % d = c.2 := Int.mul_ediv_add_emod _ _
  have hq2 : q.im = c.2 / d ∨ q.im = c.2 / d + 1 := by
    have hlo : c.2 / d ≤ q.im := by nlinarith
    have hhi : q.im ≤ c.2 / d + 1 := by nlinarith
    omega
  set s := c.2 - q.im * d
  have hx_bd : -(2 * d) < 2 * c.1 + s - q.re * (2 * d) ∧ 2 * c.1 + s - q.re * (2 * d) < 2 * d := by
    have ht2 : (2 * c.1 + s - q.re * (2 * d)) ^ 2 < 4 * d ^ 2 := by
      have : 2 * (c.1 - q.re * d) + (c.2 - q.im * d) = 2 * c.1 + s - q.re * (2 * d) := by
        dsimp [s]; ring
      rw [← this]
      nlinarith [sq_nonneg (c.2 - q.im * d)]
    constructor <;> nlinarith
  have h2d : 0 < 2 * d := by omega
  have hrem1_nn : 0 ≤ (2 * c.1 + s) % (2 * d) := Int.emod_nonneg _ (by omega)
  have hrem1_lt : (2 * c.1 + s) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
  have hdiv1 : 2 * d * ((2 * c.1 + s) / (2 * d)) + (2 * c.1 + s) % (2 * d) = 2 * c.1 + s :=
    Int.mul_ediv_add_emod _ _
  have hq1 : q.re = (2 * c.1 + s) / (2 * d) ∨ q.re = (2 * c.1 + s) / (2 * d) + 1 := by
    have hlo : (2 * c.1 + s) / (2 * d) ≤ q.re := by nlinarith
    have hhi : q.re ≤ (2 * c.1 + s) / (2 * d) + 1 := by nlinarith
    omega
  have hq_mem : ofO q ∈ candQs a b := by
    simp only [candQs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨q.im, hq2, ?_⟩
    rcases hq1 with h1 | h1
    · left; ext <;> simp [ofO, h1, s, c, d]
    · right; ext <;> simp [ofO, h1, s, c, d]
  simp only [pRems, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨⟨ofO q, hq_mem, ?_⟩, ?_⟩
  · have : toO (pSub a (pMul (ofO q) b)) = r := by
      rw [toO_sub, toO_mul, toO_ofO]
      linear_combination hq
    simpa [ofO_toO] using congrArg ofO this
  · simpa [pNorm_ofO, N_toO] using hlt

private def noShortChain : ℕ → ℤ × ℤ → ℤ × ℤ → Bool
  | 0, _, _ => true
  | n + 1, a, b =>
    (pRems a b).all fun r => decide (r ≠ (0, 0)) && noShortChain n b r

private lemma noShortChain_sound :
    ∀ n a b, b ≠ (0, 0) → noShortChain n a b = true →
      ∀ k, Chain false (toO a) (toO b) k → n < k
  | 0, _, _, _, _, k, hc => by
    cases hc <;> omega
  | n + 1, a, b, hb, h, k, hc => by
    simp only [noShortChain, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hc with
    | last h0 =>
      have hmem : (0, 0) ∈ pRems a b := by
        simpa [ofO] using isRem_mem_pRems hb h0
      exact absurd rfl (h (0, 0) hmem).1
    | @step _ _ r k' hr hr0 _ hrest =>
      have hmem : ofO r ∈ pRems a b := isRem_mem_pRems hb hr
      have ⟨hne, hsub⟩ := h (ofO r) hmem
      have hrest' : Chain false (toO b) (toO (ofO r)) k' := by simpa [toO_ofO] using hrest
      have hlt := noShortChain_sound n b (ofO r) hne hsub k' hrest'
      omega

private def exactGreedy : ℕ → ℤ × ℤ → ℤ × ℤ → Bool
  | 0, _, _ => false
  | 1, a, b => (pRems a b).any fun r => decide (r = (0, 0))
  | n + 2, a, b =>
    let grs := pGreedyRems a b
    (pRems a b).all (fun r => decide (r ≠ (0, 0))) && !grs.isEmpty &&
      grs.all fun r => decide (r ≠ (0, 0)) && exactGreedy (n + 1) b r

private lemma exactGreedy_exists :
    ∀ m a b, b ≠ (0, 0) → exactGreedy m a b = true → Chain true (toO a) (toO b) m
  | 0, _, _, _, h => by simp [exactGreedy] at h
  | 1, a, b, _, h => by
    simp only [exactGreedy, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨r, hr, rfl⟩
    exact Chain.last (by simpa [toO_zero] using mem_pRems_isRem hr)
  | n + 2, a, b, hb, h => by
    simp only [exactGreedy, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨_, hne_empty⟩, hall⟩
    cases hgrs : pGreedyRems a b with
    | nil => simp [hgrs] at hne_empty
    | cons r rest =>
      have hr_grs : r ∈ pGreedyRems a b := by rw [hgrs]; exact List.mem_cons_self ..
      have ⟨hr0, hsub⟩ := hall r hr_grs
      have hr_mem : r ∈ pRems a b ∧ ∀ r' ∈ pRems a b, pNorm r ≤ pNorm r' := by
        simpa [pGreedyRems, List.mem_filter, List.all_eq_true, decide_eq_true_eq] using hr_grs
      refine Chain.step (mem_pRems_isRem hr_mem.1) (toO_ne_zero hr0) ?_
        (exactGreedy_exists (n + 1) b r hr0 hsub)
      intro _ r' hr'
      have hmem' : ofO r' ∈ pRems a b := isRem_mem_pRems hb hr'
      have hle := hr_mem.2 (ofO r') hmem'
      simpa [N_toO, pNorm_ofO] using hle

private lemma exactGreedy_unique :
    ∀ m a b, b ≠ (0, 0) → exactGreedy m a b = true →
      ∀ k, Chain true (toO a) (toO b) k → k = m
  | 0, _, _, _, h, _, _ => by simp [exactGreedy] at h
  | 1, a, b, _, h, k, hc => by
    simp only [exactGreedy, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨r0, hr0, rfl⟩
    have h0 : IsRem (toO a) (toO b) 0 := by simpa [toO_zero] using mem_pRems_isRem hr0
    cases hc with
    | last _ => rfl
    | @step _ _ r _ _ hrne hmin _ =>
      have hle : N r ≤ N 0 := hmin rfl 0 h0
      have hge : 0 ≤ N r := N_nonneg r
      have hN0 : N (0 : O) = 0 := (N_eq_zero 0).2 rfl
      have hrz : N r = 0 := by linarith
      exact absurd ((N_eq_zero r).1 hrz) hrne
  | n + 2, a, b, hb, h, k, hc => by
    simp only [exactGreedy, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨hno0, _⟩, hall⟩
    cases hc with
    | last h0 =>
      have hmem : (0, 0) ∈ pRems a b := by
        simpa [ofO] using isRem_mem_pRems hb h0
      exact absurd rfl (hno0 (0, 0) hmem)
    | @step _ _ r k' hr hrne hmin hrest =>
      have hmem : ofO r ∈ pRems a b := isRem_mem_pRems hb hr
      have hgrs : ofO r ∈ pGreedyRems a b := by
        simp only [pGreedyRems, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
        refine ⟨hmem, fun r' hr' => ?_⟩
        have hle := hmin rfl (toO r') (mem_pRems_isRem hr')
        simpa [N_toO, pNorm_ofO] using hle
      have ⟨hne, hsub⟩ := hall (ofO r) hgrs
      have hrest' : Chain true (toO b) (toO (ofO r)) k' := by simpa [toO_ofO] using hrest
      have hk := exactGreedy_unique (n + 1) b (ofO r) hne hsub k' hrest'
      omega

private lemma chain_false_5 : Chain false A B 5 := by
  change Chain false (toO (-3, 4)) (toO (-5, 2)) 5
  exact
    Chain.step (mem_pRems_isRem (r := (-4, -1)) (by decide)) (toO_ne_zero (by decide)) (by simp) <|
    Chain.step (mem_pRems_isRem (r := (2, -2)) (by decide)) (toO_ne_zero (by decide)) (by simp) <|
    Chain.step (mem_pRems_isRem (r := (0, 1)) (by decide)) (toO_ne_zero (by decide)) (by simp) <|
    Chain.step (mem_pRems_isRem (r := (-1, 0)) (by decide)) (toO_ne_zero (by decide)) (by simp) <|
    Chain.last (by simpa [toO_zero] using mem_pRems_isRem (a := (0, 1)) (b := (-1, 0)) (r := (0, 0)) (by decide))

private lemma noShort4 : noShortChain 4 (-3, 4) (-5, 2) = true := by decide
private lemma exactGreedy6 : exactGreedy 6 (-3, 4) (-5, 2) = true := by decide

theorem main_proved :
    IsDomain O ∧
    (∀ z : O, 0 ≤ N z ∧ (N z = 0 ↔ z = 0)) ∧
    (∀ a b : O, b ≠ 0 → ∃ q r : O, a = q * b + r ∧ N r < N b) ∧
    Chain false A B 5 ∧ (∀ k, Chain false A B k → 5 ≤ k) ∧
    Chain true A B 6 ∧ (∀ k, Chain true A B k → k = 6) := by
  refine ⟨isDomain_O, fun z => ⟨N_nonneg z, N_eq_zero z⟩, euclid_div, chain_false_5, ?_, ?_, ?_⟩
  · intro k hk
    have hlt := noShortChain_sound 4 (-3, 4) (-5, 2) (by decide) noShort4 k hk
    omega
  · exact exactGreedy_exists 6 (-3, 4) (-5, 2) (by decide) exactGreedy6
  · exact exactGreedy_unique 6 (-3, 4) (-5, 2) (by decide) exactGreedy6

end OMA.P_mo_143065

theorem OMA.solution : type_of% @OMA.S_mo_143065.main :=
  OMA.P_mo_143065.main_proved
