import OMAStatements.S_mo_297137

open Real Complex EuclideanGeometry
open scoped RealInnerProductSpace

namespace MO297137

abbrev P2 := EuclideanSpace ℝ (Fin 2)

noncomputable def toC (p : P2) : ℂ := ⟨p 0, p 1⟩
noncomputable def ofC (z : ℂ) : P2 := !₂[z.re, z.im]

def dotC (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
def crossC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

lemma ofC_toC (p : P2) : ofC (toC p) = p := by
  ext i; fin_cases i <;> simp [toC, ofC]

lemma toC_inj : Function.Injective toC := fun p q h => by
  rw [← ofC_toC p, ← ofC_toC q, h]

lemma ofC_inj : Function.Injective ofC := fun x y h => by
  rw [← toC_ofC x, ← toC_ofC y, h]

@[simp] lemma toC_zero : toC 0 = 0 := by
  apply Complex.ext <;> simp [toC]

@[simp] lemma toC_add (p q : P2) : toC (p + q) = toC p + toC q := by
  apply Complex.ext <;> simp [toC]

@[simp] lemma toC_sub (p q : P2) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

@[simp] lemma ofC_add (x y : ℂ) : ofC (x + y) = ofC x + ofC y := by
  ext i; fin_cases i <;> simp [ofC]

@[simp] lemma ofC_sub (x y : ℂ) : ofC (x - y) = ofC x - ofC y := by
  ext i; fin_cases i <;> simp [ofC]

@[simp] lemma ofC_real_mul (r : ℝ) (z : ℂ) : ofC ((r : ℂ) * z) = r • ofC z := by
  ext i; fin_cases i <;> simp [ofC]

lemma inner_eq_dotC (p q : P2) : ⟪p, q⟫ = dotC (toC p) (toC q) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [dotC, toC, mul_comm]

lemma norm_eq_norm_toC (p : P2) : ‖p‖ = ‖toC p‖ := by
  have h1 : ‖p‖ ^ 2 = ‖toC p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotC, Complex.sq_norm]
    simp [dotC, Complex.normSq_apply, sq]
  nlinarith [norm_nonneg p, norm_nonneg (toC p)]

lemma div_re_eq_dotC {u v : ℂ} (hu : u ≠ 0) :
    (v / u).re = dotC u v / ‖u‖ ^ 2 := by
  simp only [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_eq_norm_sq, dotC]
  ring

lemma div_im_eq_crossC {u v : ℂ} (hu : u ≠ 0) :
    (v / u).im = crossC u v / ‖u‖ ^ 2 := by
  simp only [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_eq_norm_sq, crossC]
  ring

lemma cos_arg_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (Complex.arg (v / u)) = dotC u v / (‖u‖ * ‖v‖) := by
  rw [Complex.cos_arg (div_ne_zero hv hu), div_re_eq_dotC hu, norm_div]
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp [hu0, hv0]

lemma sin_arg_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (Complex.arg (v / u)) = crossC u v / (‖u‖ * ‖v‖) := by
  rw [Complex.sin_arg, div_im_eq_crossC hu, norm_div]
  have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp [hu0, hv0]

lemma angle_eq_abs_arg_div {p q : P2} (hp : p ≠ 0) (hq : q ≠ 0) :
    InnerProductGeometry.angle p q = |Complex.arg (toC q / toC p)| := by
  have hp' : toC p ≠ 0 := fun h => hp (toC_inj (by rw [h, toC_zero]))
  have hq' : toC q ≠ 0 := fun h => hq (toC_inj (by rw [h, toC_zero]))
  rw [InnerProductGeometry.angle, inner_eq_dotC, norm_eq_norm_toC p, norm_eq_norm_toC q,
      ← cos_arg_div hp' hq']
  set θ := Complex.arg (toC q / toC p)
  have h1 : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have h2 : θ ≤ Real.pi := Complex.arg_le_pi _
  rcases le_or_gt 0 θ with h0 | h0
  · rw [abs_of_nonneg h0, Real.arccos_cos h0 h2]
  · rw [abs_of_neg h0, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith)]

lemma eangle_eq_abs_arg_div {a b c : P2} (hab : a ≠ b) (hcb : c ≠ b) :
    EuclideanGeometry.angle a b c = |Complex.arg ((toC c - toC b) / (toC a - toC b))| := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      angle_eq_abs_arg_div (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcb),
      toC_sub, toC_sub]

lemma eangle_eq_arg_div_of_cross_nonneg {a b c : P2} (hab : a ≠ b) (hcb : c ≠ b)
    (hc : 0 ≤ crossC (toC a - toC b) (toC c - toC b)) :
    EuclideanGeometry.angle a b c = Complex.arg ((toC c - toC b) / (toC a - toC b)) := by
  rw [eangle_eq_abs_arg_div hab hcb]
  have ha : toC a - toC b ≠ 0 := sub_ne_zero.mpr (fun h => hab (toC_inj h))
  have him : 0 ≤ ((toC c - toC b) / (toC a - toC b)).im := by
    rw [div_im_eq_crossC ha]
    exact div_nonneg hc (sq_nonneg _)
  exact abs_of_nonneg (Complex.arg_nonneg_iff.mpr him)

lemma arg_pos_and_lt_pi_iff_cross_pos {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (0 < Complex.arg (v / u) ∧ Complex.arg (v / u) < Real.pi) ↔ 0 < crossC u v := by
  have him : (v / u).im = crossC u v / ‖u‖ ^ 2 := div_im_eq_crossC hu
  have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  constructor
  · rintro ⟨h1, h2⟩
    have hs : 0 < Real.sin (Complex.arg (v / u)) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [sin_arg_div hu hv] at hs
    have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    exact (div_pos_iff_of_pos_right hden).mp hs
  · intro hc
    have him' : 0 < (v / u).im := by rw [him]; exact div_pos hc hsq
    have hnonneg : 0 ≤ Complex.arg (v / u) := Complex.arg_nonneg_iff.mpr (le_of_lt him')
    have hne0 : Complex.arg (v / u) ≠ 0 := fun h0 =>
      ne_of_gt him' (Complex.arg_eq_zero_iff.mp h0).2
    exact ⟨lt_of_le_of_ne hnonneg hne0.symm,
           Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt him'))⟩

lemma arg_exp_ofReal_mul_I_eq {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

lemma arg_div_eq_sub {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : -Real.pi < Complex.arg y - Complex.arg x)
    (h2 : Complex.arg y - Complex.arg x ≤ Real.pi) :
    Complex.arg (y / x) = Complex.arg y - Complex.arg x := by
  have hx' : x = (‖x‖ : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I x).symm
  have hy' : y = (‖y‖ : ℂ) * Complex.exp ((Complex.arg y : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I y).symm
  have hdiv : y / x = ((‖y‖ / ‖x‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg y - Complex.arg x : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hy', hx']
    rw [Complex.ofReal_div, mul_div_mul_comm, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [hdiv, Complex.arg_real_mul _ (div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)),
      arg_exp_ofReal_mul_I_eq h1 h2]

lemma arg_add_pi_of_cross_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < crossC a b) :
    Complex.arg (b / a) + Complex.arg ((-a) / b) = Real.pi := by
  have h1 := (arg_pos_and_lt_pi_iff_cross_pos ha hb).mpr hc
  have hc2 : 0 < crossC b (-a) := by
    simp only [crossC, Complex.neg_re, Complex.neg_im] at hc ⊢; linarith
  have h2 := (arg_pos_and_lt_pi_iff_cross_pos hb (neg_ne_zero.mpr ha)).mpr hc2
  have hprod : (b / a) * ((-a) / b) = -1 := by field_simp [ha, hb]
  have harg1 : b / a = (‖b / a‖ : ℂ) * Complex.exp ((Complex.arg (b / a) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  have harg2 : (-a) / b = (‖(-a) / b‖ : ℂ) * Complex.exp ((Complex.arg ((-a) / b) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  have hnorm : ‖b / a‖ * ‖(-a) / b‖ = 1 := by
    rw [← norm_mul, hprod, norm_neg, norm_one]
  have hexp : Complex.exp (((Complex.arg (b / a) + Complex.arg ((-a) / b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    have hmul : (b / a) * ((-a) / b) =
        ((‖b / a‖ * ‖(-a) / b‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg (b / a) + Complex.arg ((-a) / b) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [harg1, harg2]
      calc (‖b / a‖ : ℂ) * Complex.exp ((Complex.arg (b / a) : ℂ) * Complex.I) *
            ((‖-a / b‖ : ℂ) * Complex.exp ((Complex.arg (-a / b) : ℂ) * Complex.I))
          = ((‖b / a‖ * ‖-a / b‖ : ℝ) : ℂ) *
            (Complex.exp ((Complex.arg (b / a) : ℂ) * Complex.I) *
             Complex.exp ((Complex.arg (-a / b) : ℂ) * Complex.I)) := by push_cast; ring
        _ = ((‖b / a‖ * ‖-a / b‖ : ℝ) : ℂ) *
            Complex.exp (((Complex.arg (b / a) + Complex.arg (-a / b) : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hprod, hnorm, Complex.ofReal_one, one_mul] at hmul
    exact hmul.symm
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have hk' : Complex.arg (b / a) + Complex.arg ((-a) / b) = Real.pi + k * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hdiv : ((Complex.arg (b / a) + Complex.arg ((-a) / b) : ℝ) : ℂ) =
        ((Real.pi + k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      have hrew : ((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hrew]; exact hk
    exact Complex.ofReal_injective hdiv
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
      nlinarith
  rw [hk', hk0]; simp

/-! ### Part 1: Regular n-gon achieves smallestAngle = π / n -/

noncomputable def regPt (n : ℕ) (k : Fin n) : P2 :=
  !₂[Real.cos (2 * Real.pi * (k : ℝ) / n), Real.sin (2 * Real.pi * (k : ℝ) / n)]

lemma regPt_toC (n : ℕ) (k : Fin n) :
    toC (regPt n k) = Complex.exp (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; simp [toC, regPt]
  · rw [Complex.exp_ofReal_mul_I_im]; simp [toC, regPt]

lemma regPt_inj (n : ℕ) : Function.Injective (regPt n) := by
  intro a b h
  have h1 := congrArg toC h
  rw [regPt_toC, regPt_toC, Complex.exp_eq_exp_iff_exists_int] at h1
  rcases h1 with ⟨m, hm⟩
  have hreal : 2 * Real.pi * (a : ℝ) / n = 2 * Real.pi * (b : ℝ) / n + m * (2 * Real.pi) := by
    have hdiv : ((2 * Real.pi * (a : ℝ) / n : ℝ) : ℂ) =
        ((2 * Real.pi * (b : ℝ) / n + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      have hrew : ((2 * Real.pi * (b : ℝ) / n + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (b : ℝ) / n : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hrew]; exact hm
    exact Complex.ofReal_injective hdiv
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 a)
    exact_mod_cast this
  have hdiff : ((a : ℝ) - (b : ℝ)) = (m : ℝ) * n := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hmul : (2 * Real.pi) * (((a : ℝ) - (b : ℝ)) / n) = (2 * Real.pi) * (m : ℝ) := by
      have h1' : (2 * Real.pi) * (((a : ℝ) - (b : ℝ)) / n) =
          2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (b : ℝ) / n := by ring
      linarith
    have hdiv : ((a : ℝ) - (b : ℝ)) / n = m := mul_left_cancel₀ hpi hmul
    rw [div_eq_iff (ne_of_gt hn)] at hdiv
    exact hdiv
  have ha : (a : ℝ) < n := by exact_mod_cast a.isLt
  have hb : (b : ℝ) < n := by exact_mod_cast b.isLt
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg _]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [show (0 : ℝ) ≤ b from Nat.cast_nonneg _]
  rw [hm0] at hdiff
  have hab : (a : ℝ) = (b : ℝ) := by simp at hdiff; linarith
  exact Fin.ext (by exact_mod_cast hab)

lemma regPt_sub_eq (α β : ℝ) :
    (!₂[Real.cos α, Real.sin α] : P2) - !₂[Real.cos β, Real.sin β] =
      (2 * Real.sin ((α - β) / 2)) • !₂[-Real.sin ((α + β) / 2), Real.cos ((α + β) / 2)] := by
  ext i
  fin_cases i
  · simp [Real.cos_sub_cos]; ring
  · simp [Real.sin_sub_sin]

lemma angle_regPt_ge {n : ℕ} (hn : 3 ≤ n) (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Real.pi / n ≤ EuclideanGeometry.angle (regPt n a) (regPt n b) (regPt n c) := by
  set α : ℝ := 2 * Real.pi * (a : ℝ) / n
  set β : ℝ := 2 * Real.pi * (b : ℝ) / n
  set γ : ℝ := 2 * Real.pi * (c : ℝ) / n
  set s1 := 2 * Real.sin ((α - β) / 2)
  set s2 := 2 * Real.sin ((γ - β) / 2)
  set u1 : P2 := !₂[-Real.sin ((α + β) / 2), Real.cos ((α + β) / 2)]
  set u2 : P2 := !₂[-Real.sin ((γ + β) / 2), Real.cos ((γ + β) / 2)]
  have hsub1 : regPt n a - regPt n b = s1 • u1 := regPt_sub_eq α β
  have hsub2 : regPt n c - regPt n b = s2 • u2 := regPt_sub_eq γ β
  have hu1 : ‖u1‖ = 1 := by
    have hsq : ‖u1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u1]
    nlinarith [norm_nonneg u1]
  have hu2 : ‖u2‖ = 1 := by
    have hsq : ‖u2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u2]
    nlinarith [norm_nonneg u2]
  have hs1 : s1 ≠ 0 := by
    intro h0
    have : regPt n a - regPt n b = 0 := by rw [hsub1, h0, zero_smul]
    exact hab (regPt_inj n (sub_eq_zero.mp this))
  have hs2 : s2 ≠ 0 := by
    intro h0
    have : regPt n c - regPt n b = 0 := by rw [hsub2, h0, zero_smul]
    exact hbc.symm (regPt_inj n (sub_eq_zero.mp this))
  have hinner_u : ⟪u1, u2⟫ = Real.cos ((α - γ) / 2) := by
    rw [inner_eq_dotC]
    simp only [dotC, toC, u1, u2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (α - γ) / 2 = (α + β) / 2 - (γ + β) / 2 := by ring
    rw [this, Real.cos_sub]
    ring
  have hratio : ⟪regPt n a - regPt n b, regPt n c - regPt n b⟫ /
      (‖regPt n a - regPt n b‖ * ‖regPt n c - regPt n b‖) =
      (s1 * s2 / (|s1| * |s2|)) * Real.cos ((α - γ) / 2) := by
    rw [hsub1, hsub2, inner_smul_left, inner_smul_right, hinner_u,
        norm_smul, norm_smul, hu1, hu2, mul_one, mul_one]
    simp only [Real.norm_eq_abs, conj_trivial]
    ring
  have hle_cos : (s1 * s2 / (|s1| * |s2|)) * Real.cos ((α - γ) / 2) ≤ Real.cos (Real.pi / n) := by
    have hsgn : |s1 * s2 / (|s1| * |s2|)| = 1 := by
      rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg s1) (abs_nonneg s2))]
      exact div_self (mul_ne_zero (abs_ne_zero.mpr hs1) (abs_ne_zero.mpr hs2))
    have hbound : |Real.cos ((α - γ) / 2)| ≤ Real.cos (Real.pi / n) := by
      set d : ℕ := if (a : ℕ) ≤ (c : ℕ) then (c : ℕ) - (a : ℕ) else (a : ℕ) - (c : ℕ)
      have hd1 : 1 ≤ d := by
        dsimp [d]; split_ifs with h
        · have : (a : ℕ) < c := lt_of_le_of_ne h (fun heq => hac (Fin.ext heq))
          omega
        · omega
      have hdn : d ≤ n - 1 := by
        dsimp [d]; split_ifs <;> omega
      have hcos_eq : Real.cos ((α - γ) / 2) = Real.cos (Real.pi * (d : ℝ) / n) := by
        have : |(α - γ) / 2| = Real.pi * (d : ℝ) / n := by
          dsimp [α, γ, d]
          have hn0 : (0 : ℝ) < n := by positivity
          split_ifs with h
          · rw [show (2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (c : ℝ) / n) / 2 =
                -(Real.pi * ((c : ℝ) - (a : ℝ)) / n) by ring, abs_neg, abs_of_nonneg]
            · rw [Nat.cast_sub h]
            · apply div_nonneg (mul_nonneg Real.pi_pos.le _) hn0.le
              have : (a : ℝ) ≤ c := by exact_mod_cast h
              linarith
          · push_neg at h
            rw [show (2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (c : ℝ) / n) / 2 =
                Real.pi * ((a : ℝ) - (c : ℝ)) / n by ring, abs_of_nonneg]
            · rw [Nat.cast_sub (le_of_lt h)]
            · apply div_nonneg (mul_nonneg Real.pi_pos.le _) hn0.le
              have : (c : ℝ) ≤ a := by exact_mod_cast le_of_lt h
              linarith
        rcases le_or_gt 0 ((α - γ) / 2) with hpos | hneg
        · rw [abs_of_nonneg hpos] at this; rw [this]
        · rw [abs_of_neg hneg] at this; rw [← Real.cos_neg, this]
      rw [hcos_eq]
      have hn0 : (0 : ℝ) < n := by positivity
      have h1 : Real.pi / n ≤ Real.pi * (d : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ hn0.le
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        nlinarith [Real.pi_pos]
      have h2 : Real.pi * (d : ℝ) / n ≤ Real.pi - Real.pi / n := by
        have hd_le : (d : ℝ) ≤ (n : ℝ) - 1 := by
          have : (d : ℕ) + 1 ≤ n := by omega
          have : (d : ℝ) + 1 ≤ n := by exact_mod_cast this
          linarith
        rw [show Real.pi - Real.pi / n = Real.pi * ((n : ℝ) - 1) / n by field_simp [hn0.ne']]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le) hn0.le
      have h3 : Real.pi - Real.pi / n ≤ Real.pi := by
        have : 0 < Real.pi / n := div_pos Real.pi_pos hn0
        linarith
      have h0 : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le hn0.le
      have hup : Real.cos (Real.pi * (d : ℝ) / n) ≤ Real.cos (Real.pi / n) :=
        Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h1
      have hlo : -Real.cos (Real.pi / n) ≤ Real.cos (Real.pi * (d : ℝ) / n) := by
        rw [← Real.cos_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h3⟩ h2
      exact abs_le.mpr ⟨hlo, hup⟩
    calc (s1 * s2 / (|s1| * |s2|)) * Real.cos ((α - γ) / 2)
        ≤ |(s1 * s2 / (|s1| * |s2|)) * Real.cos ((α - γ) / 2)| := le_abs_self _
      _ = |s1 * s2 / (|s1| * |s2|)| * |Real.cos ((α - γ) / 2)| := abs_mul _ _
      _ = |Real.cos ((α - γ) / 2)| := by rw [hsgn, one_mul]
      _ ≤ Real.cos (Real.pi / n) := hbound
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle, hratio]
  have hpin : Real.pi / n ∈ Set.Icc 0 Real.pi := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    refine ⟨div_nonneg Real.pi_pos.le (by positivity), ?_⟩
    exact div_le_self Real.pi_pos.le hn1
  calc Real.pi / n = Real.arccos (Real.cos (Real.pi / n)) := (Real.arccos_cos hpin.1 hpin.2).symm
    _ ≤ Real.arccos ((s1 * s2 / (|s1| * |s2|)) * Real.cos ((α - γ) / 2)) :=
        Real.arccos_le_arccos hle_cos

lemma angle_regPt_eq_pi_div_n {n : ℕ} (hn : 3 ≤ n) :
    EuclideanGeometry.angle (regPt n ⟨1, by omega⟩) (regPt n ⟨0, by omega⟩) (regPt n ⟨2, by omega⟩) =
      Real.pi / n := by
  set α : ℝ := 2 * Real.pi * 1 / n
  set β : ℝ := 2 * Real.pi * 0 / n
  set γ : ℝ := 2 * Real.pi * 2 / n
  have hsub1 : regPt n ⟨1, by omega⟩ - regPt n ⟨0, by omega⟩ =
      (2 * Real.sin ((α - β) / 2)) • !₂[-Real.sin ((α + β) / 2), Real.cos ((α + β) / 2)] := by
    simpa [regPt, α, β] using regPt_sub_eq α β
  have hsub2 : regPt n ⟨2, by omega⟩ - regPt n ⟨0, by omega⟩ =
      (2 * Real.sin ((γ - β) / 2)) • !₂[-Real.sin ((γ + β) / 2), Real.cos ((γ + β) / 2)] := by
    simpa [regPt, γ, β] using regPt_sub_eq γ β
  set u1 : P2 := !₂[-Real.sin ((α + β) / 2), Real.cos ((α + β) / 2)]
  set u2 : P2 := !₂[-Real.sin ((γ + β) / 2), Real.cos ((γ + β) / 2)]
  have hu1 : ‖u1‖ = 1 := by
    have hsq : ‖u1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u1]
    nlinarith [norm_nonneg u1]
  have hu2 : ‖u2‖ = 1 := by
    have hsq : ‖u2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u2]
    nlinarith [norm_nonneg u2]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 0 < 2 * Real.sin ((α - β) / 2) := by
    have : (α - β) / 2 = Real.pi / n := by dsimp [α, β]; ring
    rw [this]
    have h1 : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
    have h2 : Real.pi / n < Real.pi := by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hs2 : 0 < 2 * Real.sin ((γ - β) / 2) := by
    have : (γ - β) / 2 = 2 * Real.pi / n := by dsimp [γ, β]; ring
    rw [this]
    have h1 : 0 < 2 * Real.pi / n := div_pos (by positivity) (by linarith)
    have h2 : 2 * Real.pi / n < Real.pi := by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hinner_u : ⟪u1, u2⟫ = Real.cos (Real.pi / n) := by
    rw [inner_eq_dotC]
    simp only [dotC, toC, u1, u2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : Real.pi / n = (γ + β) / 2 - (α + β) / 2 := by dsimp [α, β, γ]; ring
    rw [this, Real.cos_sub]; ring
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
      hsub1, hsub2, inner_smul_left, inner_smul_right, hinner_u,
      norm_smul, norm_smul, hu1, hu2, mul_one, mul_one]
  simp only [Real.norm_eq_abs, conj_trivial, abs_of_pos hs1, abs_of_pos hs2]
  have hs1' : Real.sin ((α - β) / 2) ≠ 0 := by linarith
  have hs2' : Real.sin ((γ - β) / 2) ≠ 0 := by linarith
  have hcancel : (2 * Real.sin ((α - β) / 2)) * ((2 * Real.sin ((γ - β) / 2)) * Real.cos (Real.pi / n)) /
      (2 * Real.sin ((α - β) / 2) * (2 * Real.sin ((γ - β) / 2))) = Real.cos (Real.pi / n) := by
    field_simp [hs1', hs2']
  rw [hcancel, Real.arccos_cos (div_nonneg Real.pi_pos.le (by linarith))
      (div_le_self Real.pi_pos.le (by linarith))]

lemma exists_reg_smallestAngle {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset P2, S.card = n ∧ Real.pi / n = OMA.S_mo_297137.smallestAngle S := by
  let S : Finset P2 := Finset.univ.image (regPt n)
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (regPt_inj n), Finset.card_fin]
  · unfold OMA.S_mo_297137.smallestAngle
    set A := {θ : ℝ | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      θ = EuclideanGeometry.angle a b c}
    have hmem : Real.pi / n ∈ A := by
      refine ⟨regPt n ⟨1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
              regPt n ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
              regPt n ⟨2, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
              fun h => by have := Fin.mk.inj (regPt_inj n h); omega,
              fun h => by have := Fin.mk.inj (regPt_inj n h); omega,
              fun h => by have := Fin.mk.inj (regPt_inj n h); omega,
              (angle_regPt_eq_pi_div_n hn).symm⟩
    have hlb : ∀ θ ∈ A, Real.pi / n ≤ θ := by
      rintro θ ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨ic, _, rfl⟩
      exact angle_regPt_ge hn ia ib ic (fun h => hab (congrArg _ h))
        (fun h => hbc (congrArg _ h)) (fun h => hac (congrArg _ h))
    exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨Real.pi / n, hlb⟩ hmem)

/-! ### Part 2: Convex hull & pigeonhole upper bound + equality characterization -/

def NoCollinear (T : Finset ℂ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → b ≠ c → a ≠ c → crossC (b - a) (c - a) ≠ 0

lemma smallestAngle_le_of_triple {S : Finset P2} {a b c : P2}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    OMA.S_mo_297137.smallestAngle S ≤ EuclideanGeometry.angle a b c := by
  unfold OMA.S_mo_297137.smallestAngle
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro θ ⟨x, _, y, _, z, _, _, _, _, rfl⟩
    exact EuclideanGeometry.angle_nonneg x y z
  · exact ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl⟩

lemma smallestAngle_eq_zero_of_collinear {S : Finset P2} {a b c : P2}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcol : crossC (toC b - toC a) (toC c - toC a) = 0) :
    OMA.S_mo_297137.smallestAngle S ≤ 0 := by
  set u := toC b - toC a
  set v := toC c - toC a
  have hu : u ≠ 0 := sub_ne_zero.mpr (fun h => hab (toC_inj h).symm)
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hac (toC_inj h).symm)
  have him : (v / u).im = 0 := by rw [div_im_eq_crossC hu, hcol, zero_div]
  have hre : (v / u).re ≠ 0 := by
    intro hr
    have h0 : v / u = 0 := Complex.ext hr him
    exact div_ne_zero hv hu h0
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · have hratio : (toC c - toC b) / (toC a - toC b) = 1 - v / u := by
      have h1 : toC a - toC b = -u := by dsimp [u]; ring
      have h2 : toC c - toC b = v - u := by dsimp [u, v]; ring
      rw [h1, h2]; field_simp [hu]; ring
    have harg0 : Complex.arg ((toC c - toC b) / (toC a - toC b)) = 0 := by
      rw [hratio]
      exact Complex.arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [him]⟩
    have hang : EuclideanGeometry.angle a b c = 0 := by
      rw [eangle_eq_abs_arg_div hab hbc.symm, harg0, abs_zero]
    rw [← hang]
    exact smallestAngle_le_of_triple ha hb hc hab hbc hac
  · have harg0 : Complex.arg ((toC c - toC a) / (toC b - toC a)) = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hpos, him⟩
    have hang : EuclideanGeometry.angle b a c = 0 := by
      rw [eangle_eq_abs_arg_div hab.symm hac.symm, harg0, abs_zero]
    rw [← hang]
    exact smallestAngle_le_of_triple hb ha hc hab.symm hac hbc

def InRightHalf (z : ℂ) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

lemma inRightHalf_ne_zero {z : ℂ} (hz : InRightHalf z) : z ≠ 0 := by
  intro h
  rcases hz with h1 | ⟨_, h2⟩
  · simp [h] at h1
  · simp [h] at h2

lemma arg_bounds_of_inRightHalf {z : ℂ} (hz : InRightHalf z) :
    -(Real.pi / 2) < Complex.arg z ∧ Complex.arg z ≤ Real.pi / 2 := by
  rcases hz with hre | ⟨hre, him⟩
  · have hne : z ≠ 0 := fun h => by simp [h] at hre
    have hcos : 0 < Real.cos (Complex.arg z) := by
      rw [Complex.cos_arg hne]
      exact div_pos hre (norm_pos_iff.mpr hne)
    have hlo : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
    have hhi : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
    constructor
    · by_contra hle
      push_neg at hle
      have hneg : Real.cos (Complex.arg z) ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    · by_contra hgt
      push_neg at hgt
      have hneg : Real.cos (Complex.arg z) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hgt) (by linarith [Real.pi_pos])
      linarith
  · have harg : Complex.arg z = Real.pi / 2 := by
      have : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      rw [this, Complex.arg_real_mul _ him, Complex.arg_I]
    rw [harg]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩

lemma arg_sub_of_inRightHalf {z1 z2 : ℂ} (h1 : InRightHalf z1) (h2 : InRightHalf z2) :
    Complex.arg (z2 / z1) = Complex.arg z2 - Complex.arg z1 := by
  have b1 := arg_bounds_of_inRightHalf h1
  have b2 := arg_bounds_of_inRightHalf h2
  exact arg_div_eq_sub (inRightHalf_ne_zero h1) (inRightHalf_ne_zero h2)
    (by linarith) (by linarith)

lemma cross_pos_iff_arg_lt_of_inRightHalf {z1 z2 : ℂ} (h1 : InRightHalf z1) (h2 : InRightHalf z2) :
    0 < crossC z1 z2 ↔ Complex.arg z1 < Complex.arg z2 := by
  rw [← arg_pos_and_lt_pi_iff_cross_pos (inRightHalf_ne_zero h1) (inRightHalf_ne_zero h2),
      arg_sub_of_inRightHalf h1 h2]
  have b1 := arg_bounds_of_inRightHalf h1
  have b2 := arg_bounds_of_inRightHalf h2
  constructor
  · intro h; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

def IsHullEdge (T : Finset ℂ) (u w : ℂ) : Prop :=
  u ∈ T ∧ w ∈ T ∧ u ≠ w ∧ ∀ p ∈ T, 0 ≤ crossC (w - u) (p - u)

lemma crossC_self (u : ℂ) : crossC u u = 0 := by simp [crossC]; ring
lemma crossC_skew (u v : ℂ) : crossC u v = -crossC v u := by simp [crossC]; ring
lemma crossC_sub_right (u v w : ℂ) : crossC (w - u) (v - w) = crossC (w - u) (v - u) := by
  simp [crossC]; ring

lemma exists_lex_min {T : Finset ℂ} (hT : T.Nonempty) :
    ∃ v0 ∈ T, ∀ p ∈ T, p ≠ v0 → InRightHalf (p - v0) := by
  obtain ⟨u, huT, humin⟩ := Finset.exists_min_image T (fun z : ℂ => z.re) hT
  let T' := T.filter (fun z : ℂ => z.re = u.re)
  have hT' : T'.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huT, rfl⟩⟩
  obtain ⟨v0, hv0', hv0min⟩ := Finset.exists_min_image T' (fun z : ℂ => z.im) hT'
  have hv0T : v0 ∈ T := (Finset.mem_filter.mp hv0').1
  have hv0re : v0.re = u.re := (Finset.mem_filter.mp hv0').2
  refine ⟨v0, hv0T, fun p hp hpne => ?_⟩
  have hle : v0.re ≤ p.re := by rw [hv0re]; exact humin p hp
  rcases lt_or_eq_of_le hle with hlt | heq
  · left; simp [hlt]
  · right
    have hp' : p ∈ T' := Finset.mem_filter.mpr ⟨hp, by rw [← heq, hv0re]⟩
    have him : v0.im ≤ p.im := hv0min p hp'
    have him_lt : v0.im < p.im := lt_of_le_of_ne him (fun hi => hpne (Complex.ext heq.symm hi.symm))
    exact ⟨by simp [heq], by simp [him_lt]⟩

lemma exists_first_hull_edge {T : Finset ℂ} (hcard : 3 ≤ T.card) (hnc : NoCollinear T)
    {v0 : ℂ} (hv0 : v0 ∈ T) (hright : ∀ p ∈ T, p ≠ v0 → InRightHalf (p - v0)) :
    ∃ v1 ∈ T, IsHullEdge T v0 v1 := by
  have hne : (T.erase v0).Nonempty := by
    have : (T.erase v0).card = T.card - 1 := Finset.card_erase_of_mem hv0
    exact Finset.card_pos.mp (by omega)
  obtain ⟨v1, hv1e, hv1min⟩ := Finset.exists_min_image (T.erase v0) (fun p => Complex.arg (p - v0)) hne
  have hv1T : v1 ∈ T := Finset.mem_of_mem_erase hv1e
  have hv1ne : v1 ≠ v0 := Finset.ne_of_mem_erase hv1e
  refine ⟨v1, hv1T, hv0, hv1T, hv1ne.symm, fun p hp => ?_⟩
  by_cases hp0 : p = v0
  · subst hp0; simp [crossC]
  by_cases hp1 : p = v1
  · subst hp1; simp [crossC_self]
  have hle : Complex.arg (v1 - v0) ≤ Complex.arg (p - v0) :=
    hv1min p (Finset.mem_erase.mpr ⟨hp0, hp⟩)
  have hr1 : InRightHalf (v1 - v0) := hright v1 hv1T hv1ne
  have hrp : InRightHalf (p - v0) := hright p hp hp0
  have hne_arg : Complex.arg (v1 - v0) ≠ Complex.arg (p - v0) := by
    intro heq
    have hdiv : Complex.arg ((p - v0) / (v1 - v0)) = 0 := by
      rw [arg_sub_of_inRightHalf hr1 hrp, heq, sub_self]
    have hsin : Real.sin (Complex.arg ((p - v0) / (v1 - v0))) = 0 := by rw [hdiv, Real.sin_zero]
    rw [sin_arg_div (inRightHalf_ne_zero hr1) (inRightHalf_ne_zero hrp)] at hsin
    have hcr : crossC (v1 - v0) (p - v0) = 0 :=
      (div_eq_zero_iff.mp hsin).resolve_right
        (mul_ne_zero (norm_ne_zero_iff.mpr (inRightHalf_ne_zero hr1))
                     (norm_ne_zero_iff.mpr (inRightHalf_ne_zero hrp)))
    exact hnc v0 hv0 v1 hv1T p hp hv1ne.symm (Ne.symm hp1) (Ne.symm hp0) hcr
  exact le_of_lt ((cross_pos_iff_arg_lt_of_inRightHalf hr1 hrp).mpr (lt_of_le_of_ne hle hne_arg))

lemma exists_next_hull_edge {T : Finset ℂ} (hcard : 3 ≤ T.card) (hnc : NoCollinear T)
    {u w : ℂ} (h : IsHullEdge T u w) :
    ∃ w' ∈ T, w' ≠ u ∧ IsHullEdge T w w' := by
  rcases h with ⟨huT, hwT, huw, hpos⟩
  let R := (T.erase u).erase w
  have hR : R.Nonempty := by
    have h1 : 1 ≤ R.card := by
      have : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem huT
      have hw' : w ∈ T.erase u := Finset.mem_erase.mpr ⟨huw.symm, hwT⟩
      have : R.card = (T.erase u).card - 1 := Finset.card_erase_of_mem hw'
      omega
    exact Finset.card_pos.mp (by omega)
  set d := w - u
  have hd : d ≠ 0 := sub_ne_zero.mpr huw.symm
  obtain ⟨w', hw'R, hw'min⟩ := Finset.exists_min_image R (fun p => Complex.arg ((p - w) / d)) hR
  have hw'ne_w : w' ≠ w := Finset.ne_of_mem_erase hw'R
  have hw'e : w' ∈ T.erase u := Finset.mem_of_mem_erase hw'R
  have hw'ne_u : w' ≠ u := Finset.ne_of_mem_erase hw'e
  have hw'T : w' ∈ T := Finset.mem_of_mem_erase hw'e
  have harg_mem : ∀ p ∈ R, 0 < Complex.arg ((p - w) / d) ∧ Complex.arg ((p - w) / d) < Real.pi := by
    intro p hpR
    have hpw : p ≠ w := Finset.ne_of_mem_erase hpR
    have hpe : p ∈ T.erase u := Finset.mem_of_mem_erase hpR
    have hpu : p ≠ u := Finset.ne_of_mem_erase hpe
    have hpT : p ∈ T := Finset.mem_of_mem_erase hpe
    have hcr : 0 < crossC d (p - w) := by
      rw [crossC_sub_right]
      exact lt_of_le_of_ne (hpos p hpT) (Ne.symm (hnc u huT w hwT p hpT huw hpw.symm hpu.symm))
    exact (arg_pos_and_lt_pi_iff_cross_pos hd (sub_ne_zero.mpr hpw)).mpr hcr
  refine ⟨w', hw'T, hw'ne_u, hwT, hw'T, hw'ne_w.symm, fun p hp => ?_⟩
  by_cases hpw : p = w
  · subst hpw; simp [crossC]
  by_cases hpw' : p = w'
  · subst hpw'; simp [crossC_self]
  by_cases hpu : p = u
  · rw [hpu]
    have hcr : 0 < crossC d (w' - w) := by
      rw [crossC_sub_right]
      exact lt_of_le_of_ne (hpos w' hw'T) (Ne.symm (hnc u huT w hwT w' hw'T huw hw'ne_w.symm hw'ne_u.symm))
    have : crossC (w' - w) (u - w) = crossC d (w' - w) := by dsimp [d]; simp [crossC]; ring
    linarith
  have hpR : p ∈ R := Finset.mem_erase.mpr ⟨hpw, Finset.mem_erase.mpr ⟨hpu, hp⟩⟩
  have hle : Complex.arg ((w' - w) / d) ≤ Complex.arg ((p - w) / d) := hw'min p hpR
  have hb1 := harg_mem w' hw'R
  have hb2 := harg_mem p hpR
  have hdiv : ((p - w) / d) / ((w' - w) / d) = (p - w) / (w' - w) := div_div_div_cancel_right₀ hd _ _
  have harg_sub : Complex.arg ((p - w) / (w' - w)) =
      Complex.arg ((p - w) / d) - Complex.arg ((w' - w) / d) := by
    rw [← hdiv]
    exact arg_div_eq_sub (div_ne_zero (sub_ne_zero.mpr hw'ne_w) hd)
      (div_ne_zero (sub_ne_zero.mpr hpw) hd) (by linarith) (by linarith)
  have hlt : Complex.arg ((w' - w) / d) < Complex.arg ((p - w) / d) := by
    apply lt_of_le_of_ne hle
    intro heq
    have h0 : Complex.arg ((p - w) / (w' - w)) = 0 := by rw [harg_sub, heq, sub_self]
    have hs : Real.sin (Complex.arg ((p - w) / (w' - w))) = 0 := by rw [h0, Real.sin_zero]
    rw [sin_arg_div (sub_ne_zero.mpr hw'ne_w) (sub_ne_zero.mpr hpw)] at hs
    have hcr : crossC (w' - w) (p - w) = 0 :=
      (div_eq_zero_iff.mp hs).resolve_right
        (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw'ne_w))
                     (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpw)))
    exact hnc w hwT w' hw'T p hp hw'ne_w.symm (Ne.symm hpw') (Ne.symm hpw) hcr
  have hpos' : 0 < crossC (w' - w) (p - w) := by
    rw [← arg_pos_and_lt_pi_iff_cross_pos (sub_ne_zero.mpr hw'ne_w) (sub_ne_zero.mpr hpw), harg_sub]
    exact ⟨by linarith, by linarith⟩
  exact le_of_lt hpos'

lemma hull_edge_unique_out {T : Finset ℂ} (hnc : NoCollinear T) {u w1 w2 : ℂ}
    (h1 : IsHullEdge T u w1) (h2 : IsHullEdge T u w2) : w1 = w2 := by
  by_contra hne
  have c1 : 0 ≤ crossC (w1 - u) (w2 - u) := h1.2.2.2 w2 h2.2.1
  have c2 : 0 ≤ crossC (w2 - u) (w1 - u) := h2.2.2.2 w1 h1.2.1
  rw [crossC_skew] at c2
  have c0 : crossC (w1 - u) (w2 - u) = 0 := by linarith
  exact hnc u h1.1 w1 h1.2.1 w2 h2.2.1 h1.2.2.1 hne h2.2.2.1 c0

/-- Vertex wedge pigeonhole lemma: at any hull vertex `w` between `u` and `w'`,
    the interior angle `∠ u w w'` is at least `(S.card - 2) * θ₀`. -/
lemma vertex_wedge_bound {S : Finset P2} {T : Finset ℂ} (hT : T = S.image toC)
    (hnc : NoCollinear T) {u w w' : ℂ} (h1 : IsHullEdge T u w) (h2 : IsHullEdge T w w')
    (huw' : u ≠ w') (hn : 3 ≤ S.card) :
    ((S.card - 2 : ℕ) : ℝ) * OMA.S_mo_297137.smallestAngle S ≤
      EuclideanGeometry.angle (ofC u) (ofC w) (ofC w') := by
  have hTcard : T.card = S.card := by rw [hT, Finset.card_image_of_injective _ toC_inj]
  set d := w' - w
  have hd : d ≠ 0 := sub_ne_zero.mpr h2.2.2.1.symm
  let β : ℂ → ℝ := fun p => Complex.arg ((p - w) / d)
  have hβ_w' : β w' = 0 := by simp [β, d, div_self hd]
  have hβ_pos : ∀ p ∈ T, p ≠ w → p ≠ w' → 0 < β p ∧ β p < Real.pi := by
    intro p hp hpw hpw'
    have hcr : 0 < crossC d (p - w) :=
      lt_of_le_of_ne (h2.2.2.2 p hp) (Ne.symm (hnc w h2.1 w' h2.2.1 p hp h2.2.2.1 (Ne.symm hpw') (Ne.symm hpw)))
    exact (arg_pos_and_lt_pi_iff_cross_pos hd (sub_ne_zero.mpr hpw)).mpr hcr
  have hβ_mem : ∀ p ∈ T.erase w, 0 ≤ β p ∧ β p < Real.pi := by
    intro p hp
    have hpw := Finset.ne_of_mem_erase hp
    have hpT := Finset.mem_of_mem_erase hp
    by_cases hpw' : p = w'
    · subst hpw'; rw [hβ_w']; exact ⟨le_rfl, Real.pi_pos⟩
    · have := hβ_pos p hpT hpw hpw'; exact ⟨le_of_lt this.1, this.2⟩
  have hβ_le_u : ∀ p ∈ T.erase w, β p ≤ β u := by
    intro p hp
    have hpw := Finset.ne_of_mem_erase hp
    have hpT := Finset.mem_of_mem_erase hp
    by_cases hpu : p = u
    · subst hpu; exact le_rfl
    have hcr : 0 < crossC (p - w) (u - w) := by
      have h1' : 0 < crossC (w - u) (p - u) :=
        lt_of_le_of_ne (h1.2.2.2 p hpT) (Ne.symm (hnc u h1.1 w h1.2.1 p hpT h1.2.2.1 (Ne.symm hpw) (Ne.symm hpu)))
      have heq : crossC (p - w) (u - w) = crossC (w - u) (p - u) := by simp [crossC]; ring
      linarith
    have hdiv : ((u - w) / d) / ((p - w) / d) = (u - w) / (p - w) := div_div_div_cancel_right₀ hd _ _
    have hbm_p := hβ_mem p hp
    have hbm_u := hβ_mem u (Finset.mem_erase.mpr ⟨h1.2.2.1, h1.1⟩)
    have hsub : Complex.arg ((u - w) / (p - w)) = β u - β p := by
      rw [← hdiv]
      exact arg_div_eq_sub (div_ne_zero (sub_ne_zero.mpr hpw) hd)
        (div_ne_zero (sub_ne_zero.mpr h1.2.2.1) hd) (by linarith) (by linarith)
    have hpos := (arg_pos_and_lt_pi_iff_cross_pos (sub_ne_zero.mpr hpw) (sub_ne_zero.mpr h1.2.2.1)).mpr hcr
    rw [hsub] at hpos
    linarith
  have hβ_u_eq : β u = EuclideanGeometry.angle (ofC u) (ofC w) (ofC w') := by
    rw [EuclideanGeometry.angle_comm]
    have hcr : 0 ≤ crossC (toC (ofC w') - toC (ofC w)) (toC (ofC u) - toC (ofC w)) := by
      rw [toC_ofC, toC_ofC, toC_ofC]; exact h2.2.2.2 u h1.1
    rw [eangle_eq_arg_div_of_cross_nonneg (fun h => h2.2.2.1 (ofC_inj h).symm)
        (fun h => h1.2.2.1 (ofC_inj h)) hcr, toC_ofC, toC_ofC, toC_ofC]
  have hβ_inj : Set.InjOn β (T.erase w : Set ℂ) := by
    intro p hp q hq heq
    by_contra hpq
    have hpw := Finset.ne_of_mem_erase hp
    have hqw := Finset.ne_of_mem_erase hq
    have hpT := Finset.mem_of_mem_erase hp
    have hqT := Finset.mem_of_mem_erase hq
    have hbm_p := hβ_mem p hp
    have hbm_q := hβ_mem q hq
    have hdiv : ((q - w) / d) / ((p - w) / d) = (q - w) / (p - w) := div_div_div_cancel_right₀ hd _ _
    have heq' : Complex.arg ((p - w) / d) = Complex.arg ((q - w) / d) := heq
    have hsub : Complex.arg ((q - w) / (p - w)) = 0 := by
      rw [← hdiv, arg_div_eq_sub (div_ne_zero (sub_ne_zero.mpr hpw) hd)
        (div_ne_zero (sub_ne_zero.mpr hqw) hd) (by linarith) (by linarith), heq', sub_self]
    have hs : Real.sin (Complex.arg ((q - w) / (p - w))) = 0 := by rw [hsub, Real.sin_zero]
    rw [sin_arg_div (sub_ne_zero.mpr hpw) (sub_ne_zero.mpr hqw)] at hs
    have hcr : crossC (p - w) (q - w) = 0 :=
      (div_eq_zero_iff.mp hs).resolve_right
        (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpw))
                     (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqw)))
    exact hnc w h2.1 p hpT q hqT (Ne.symm hpw) hpq (Ne.symm hqw) hcr
  let B := (T.erase w).image β
  have hBcard : B.card = S.card - 1 := by
    rw [Finset.card_image_of_injOn hβ_inj, Finset.card_erase_of_mem h2.1, hTcard]
  let e : Fin (S.card - 1) ↪o ℝ := B.orderEmbOfFin hBcard
  have he_mem : ∀ i, e i ∈ B := fun i => Finset.orderEmbOfFin_mem B hBcard i
  have he0 : e ⟨0, by omega⟩ = 0 := by
    have h0B : (0 : ℝ) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin B hBcard]
      rw [Finset.mem_coe, ← hβ_w']
      exact Finset.mem_image_of_mem β (Finset.mem_erase.mpr ⟨h2.2.2.1.symm, h2.2.1⟩)
    rcases h0B with ⟨j, hj⟩
    have hle1 : e ⟨0, by omega⟩ ≤ 0 := by rw [← hj]; exact e.monotone (Nat.zero_le _)
    have hle2 : 0 ≤ e ⟨0, by omega⟩ := by
      rcases Finset.mem_image.mp (he_mem ⟨0, by omega⟩) with ⟨p, hp, hp'⟩
      rw [← hp']; exact (hβ_mem p hp).1
    linarith
  have helast : e ⟨S.card - 2, by omega⟩ = β u := by
    have huB : β u ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin B hBcard, Finset.mem_coe]
      exact Finset.mem_image_of_mem β (Finset.mem_erase.mpr ⟨h1.2.2.1, h1.1⟩)
    rcases huB with ⟨j, hj⟩
    have hjle : j ≤ ⟨S.card - 2, by omega⟩ := by
      change (j : ℕ) ≤ S.card - 2; omega
    have hle1 : β u ≤ e ⟨S.card - 2, by omega⟩ := by rw [← hj]; exact e.monotone hjle
    have hle2 : e ⟨S.card - 2, by omega⟩ ≤ β u := by
      rcases Finset.mem_image.mp (he_mem ⟨S.card - 2, by omega⟩) with ⟨p, hp, hp'⟩
      rw [← hp']; exact hβ_le_u p hp
    linarith
  have hgap : ∀ i : Fin (S.card - 2),
      OMA.S_mo_297137.smallestAngle S ≤ e ⟨i.1 + 1, by omega⟩ - e ⟨i.1, by omega⟩ := by
    intro i
    rcases Finset.mem_image.mp (he_mem ⟨i.1, by omega⟩) with ⟨p, hp, hp_eq⟩
    rcases Finset.mem_image.mp (he_mem ⟨i.1 + 1, by omega⟩) with ⟨q, hq, hq_eq⟩
    have hlt : β p < β q := by
      rw [hp_eq, hq_eq]; exact e.strictMono (by show (i.1 : ℕ) < i.1 + 1; omega)
    have hpw := Finset.ne_of_mem_erase hp
    have hqw := Finset.ne_of_mem_erase hq
    have hpT := Finset.mem_of_mem_erase hp
    have hqT := Finset.mem_of_mem_erase hq
    have hpq : p ≠ q := fun h => ne_of_lt hlt (congrArg β h)
    have hbm_p := hβ_mem p hp
    have hbm_q := hβ_mem q hq
    have hdiv : ((q - w) / d) / ((p - w) / d) = (q - w) / (p - w) := div_div_div_cancel_right₀ hd _ _
    have hsub : Complex.arg ((q - w) / (p - w)) = β q - β p := by
      rw [← hdiv]
      exact arg_div_eq_sub (div_ne_zero (sub_ne_zero.mpr hpw) hd)
        (div_ne_zero (sub_ne_zero.mpr hqw) hd) (by linarith) (by linarith)
    have hcr : 0 ≤ crossC (p - w) (q - w) := by
      apply le_of_lt
      rw [← arg_pos_and_lt_pi_iff_cross_pos (sub_ne_zero.mpr hpw) (sub_ne_zero.mpr hqw), hsub]
      exact ⟨by linarith, by linarith⟩
    have hang : EuclideanGeometry.angle (ofC p) (ofC w) (ofC q) = β q - β p := by
      rw [eangle_eq_arg_div_of_cross_nonneg (fun h => hpw (ofC_inj h))
          (fun h => hqw (ofC_inj h)) (by simpa [toC_ofC] using hcr),
          toC_ofC, toC_ofC, toC_ofC, hsub]
    have memS : ∀ z ∈ T, ofC z ∈ S := by
      intro z hz
      rw [hT] at hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rwa [ofC_toC]
    rw [← hp_eq, ← hq_eq, ← hang]
    exact smallestAngle_le_of_triple (memS p hpT) (memS w h2.1) (memS q hqT)
      (fun h => hpw (ofC_inj h)) (fun h => hqw (ofC_inj h).symm) (fun h => hpq (ofC_inj h))
  have hsum_le : ∑ i : Fin (S.card - 2), OMA.S_mo_297137.smallestAngle S ≤
      ∑ i : Fin (S.card - 2), (e ⟨i.1 + 1, by omega⟩ - e ⟨i.1, by omega⟩) :=
    Finset.sum_le_sum (fun i _ => hgap i)
  have htele : ∀ k (hk : k ≤ S.card - 2),
      ∑ i : Fin k, (e ⟨i.1 + 1, by omega⟩ - e ⟨i.1, by omega⟩) =
      e ⟨k, by omega⟩ - e ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htele (S.card - 2) le_rfl,
      helast, he0, sub_zero, hβ_u_eq] at hsum_le
  exact hsum_le

/-- Build the periodic convex hull cycle `v : ℕ → ℂ` of period `m` (`3 ≤ m ≤ T.card`). -/
lemma exists_hull_cycle {T : Finset ℂ} (hcard : 3 ≤ T.card) (hnc : NoCollinear T) :
    ∃ (m : ℕ) (v : ℕ → ℂ),
      3 ≤ m ∧ m ≤ T.card ∧
      (∀ k, IsHullEdge T (v k) (v (k + 1))) ∧
      (∀ k, v (k + m) = v k) ∧
      (∀ i j, i < m → j < m → v i = v j → i = j) ∧
      (∀ k, 1 ≤ k → k < m - 1 →
        EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) =
          Complex.arg (v (k + 1) - v 0) - Complex.arg (v k - v 0)) ∧
      (EuclideanGeometry.angle (ofC (v 1)) (ofC (v 0)) (ofC (v (m - 1))) =
        Complex.arg (v (m - 1) - v 0) - Complex.arg (v 1 - v 0)) := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0T, hright⟩ := exists_lex_min hTne
  obtain ⟨v1, hv1T, hedge0⟩ := exists_first_hull_edge hcard hnc hv0T hright
  let step : ℂ × ℂ → ℂ × ℂ := fun p =>
    if h : IsHullEdge T p.1 p.2 then
      (p.2, Classical.choose (exists_next_hull_edge hcard hnc h))
    else p
  let seq : ℕ → ℂ × ℂ := fun k => step^[k] (v0, v1)
  let v : ℕ → ℂ := fun k => (seq k).1
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k => Function.iterate_succ_apply' step k (v0, v1)
  have hseq_edge : ∀ k, IsHullEdge T (seq k).1 (seq k).2 ∧ (seq (k + 1)).1 = (seq k).2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨hedge0, ?_⟩
      simp [seq, step, hedge0]
    | succ k ih =>
      have hk : IsHullEdge T (seq k).1 (seq k).2 := ih.1
      have hnext := Classical.choose_spec (exists_next_hull_edge hcard hnc hk)
      have heq : seq (k + 1) = ((seq k).2, Classical.choose (exists_next_hull_edge hcard hnc hk)) := by
        rw [hseq_succ]; simp [step, hk]
      have hk1 : IsHullEdge T (seq (k + 1)).1 (seq (k + 1)).2 := by
        rw [heq]; exact hnext.2.2
      refine ⟨hk1, ?_⟩
      rw [hseq_succ]; simp [step, hk1]
  have hv_edge : ∀ k, IsHullEdge T (v k) (v (k + 1)) := fun k => by
    have := hseq_edge k
    simpa [v, this.2] using this.1
  have hv0 : v 0 = v0 := rfl
  have hv1 : v 1 = v1 := by
    have := (hseq_edge 0).2
    simpa [v, seq] using this
  have hv2_ne : v 2 ≠ v0 := by
    have h0 := Classical.choose_spec (exists_next_hull_edge hcard hnc hedge0)
    have h1 : seq 1 = (v1, Classical.choose (exists_next_hull_edge hcard hnc hedge0)) := by
      simp [seq, step, hedge0]
    have h2 : v 2 = (seq 1).2 := (hseq_edge 1).2
    rw [h2, h1]; exact h0.2.1
  have hmono : ∀ k, v k ≠ v0 → v (k + 1) ≠ v0 →
      Complex.arg (v k - v0) < Complex.arg (v (k + 1) - v0) := by
    intro k hk0 hk1
    have hed := hv_edge k
    have hrk := hright (v k) hed.1 hk0
    have hrk1 := hright (v (k + 1)) hed.2.1 hk1
    have hcr : 0 < crossC (v k - v0) (v (k + 1) - v0) := by
      have h1 : 0 < crossC (v (k + 1) - v k) (v0 - v k) :=
        lt_of_le_of_ne (hed.2.2.2 v0 hv0T)
          (Ne.symm (hnc (v k) hed.1 (v (k + 1)) hed.2.1 v0 hv0T hed.2.2.1 hk1 hk0))
      have heq : crossC (v k - v0) (v (k + 1) - v0) = crossC (v (k + 1) - v k) (v0 - v k) := by
        simp [crossC]; ring
      linarith
    exact (cross_pos_iff_arg_lt_of_inRightHalf hrk hrk1).mp hcr
  have hex_ret : ∃ k, 1 ≤ k ∧ v k = v0 := by
    by_contra hno
    push_neg at hno
    have hstr : StrictMono (fun k : ℕ => Complex.arg (v (k + 1) - v0)) :=
      strictMono_nat_of_lt_succ (fun k => hmono (k + 1) (hno (k + 1) (by omega)) (hno (k + 2) (by omega)))
    have hinj : Function.Injective (fun k : ℕ => v (k + 1)) := fun a b hab =>
      hstr.injective (by simp [hab])
    have hsub : (Finset.range (T.card + 1)).image (fun k => v (k + 1)) ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact (hv_edge (k + 1)).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
    omega
  let m := Nat.find hex_ret
  have hm_spec : 1 ≤ m ∧ v m = v0 := Nat.find_spec hex_ret
  have hm_min : ∀ k, 1 ≤ k → k < m → v k ≠ v0 := fun k hk1 hkm h =>
    Nat.find_min hex_ret hkm ⟨hk1, h⟩
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm1 : m ≠ 1 := fun h => (hv_edge 0).2.2.1 (by rw [hv0, ← hm_spec.2, h, hv1])
    have hm2 : m ≠ 2 := fun h => hv2_ne (by rw [← h, hm_spec.2])
    omega
  have harg_str : ∀ i j, 1 ≤ i → i < j → j < m → Complex.arg (v i - v0) < Complex.arg (v j - v0) := by
    intro i j hi hij hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
      · exact lt_trans (ih hlt (by omega))
          (hmono j (hm_min j (by omega) (by omega)) (hm_min (j + 1) (by omega) hjm))
      · exact hmono i (hm_min i hi (by omega)) (hm_min (i + 1) (by omega) hjm)
  have hdist : ∀ i j, i < m → j < m → v i = v j → i = j := by
    intro i j him hjm hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hjm him hij.symm (Ne.symm hne) (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hm_min j (by omega) hjm (by rw [← hij, hv0])
    · exact ne_of_lt (harg_str i j hi hlt hjm) (by rw [hij])
  have hm_le : m ≤ T.card := by
    have hinj : Set.InjOn v (Finset.range m : Set ℕ) := fun i hi j hj h =>
      hdist i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
    have hsub : (Finset.range m).image v ⊆ T := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (hv_edge k).1
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  have hvm1 : v (m + 1) = v 1 := by
    have he1 : IsHullEdge T v0 (v (m + 1)) := by rw [← hm_spec.2]; exact hv_edge m
    have he2 : IsHullEdge T v0 (v 1) := by rw [← hv0]; exact hv_edge 0
    exact hull_edge_unique_out hnc he1 he2
  have hseq_m : seq m = seq 0 := by
    have h1 : (seq m).1 = (seq 0).1 := hm_spec.2
    have h2 : (seq m).2 = (seq 0).2 := by rw [← (hseq_edge m).2, ← (hseq_edge 0).2]; exact hvm1
    exact Prod.ext h1 h2
  have hper : ∀ k, v (k + m) = v k := by
    intro k
    change (step^[k + m] (v0, v1)).1 = (step^[k] (v0, v1)).1
    rw [Function.iterate_add_apply]
    exact congrArg Prod.fst (congrArg (step^[k]) hseq_m)
  refine ⟨m, v, hm3, hm_le, hv_edge, hper, hdist, ?_, ?_⟩
  · intro k hk1 hkm
    have hrk := hright (v k) (hv_edge k).1 (hm_min k hk1 (by omega))
    have hrk1 := hright (v (k + 1)) (hv_edge (k + 1)).1 (hm_min (k + 1) (by omega) (by omega))
    have hlt := hmono k (hm_min k hk1 (by omega)) (hm_min (k + 1) (by omega) (by omega))
    have hcr : 0 ≤ crossC (v k - v0) (v (k + 1) - v0) :=
      le_of_lt ((cross_pos_iff_arg_lt_of_inRightHalf hrk hrk1).mpr hlt)
    rw [hv0, eangle_eq_arg_div_of_cross_nonneg (fun h => hm_min k hk1 (by omega) (ofC_inj h))
        (fun h => hm_min (k + 1) (by omega) (by omega) (ofC_inj h))
        (by simpa [toC_ofC] using hcr), toC_ofC, toC_ofC, toC_ofC,
        arg_sub_of_inRightHalf hrk hrk1]
  · have hr1 := hright (v 1) (hv_edge 1).1 (hm_min 1 le_rfl (by omega))
    have hrm := hright (v (m - 1)) (hv_edge (m - 1)).1 (hm_min (m - 1) (by omega) (by omega))
    have hlt := harg_str 1 (m - 1) le_rfl (by omega) (by omega)
    have hcr : 0 ≤ crossC (v 1 - v0) (v (m - 1) - v0) :=
      le_of_lt ((cross_pos_iff_arg_lt_of_inRightHalf hr1 hrm).mpr hlt)
    rw [hv0, eangle_eq_arg_div_of_cross_nonneg (fun h => hm_min 1 le_rfl (by omega) (ofC_inj h))
        (fun h => hm_min (m - 1) (by omega) (by omega) (ofC_inj h))
        (by simpa [toC_ofC] using hcr), toC_ofC, toC_ofC, toC_ofC,
        arg_sub_of_inRightHalf hr1 hrm]

/-- Sum of interior angles of the convex hull cycle equals `(m - 2) * π`. -/
lemma sum_hull_interior_angles {T : Finset ℂ} (hnc : NoCollinear T) {m : ℕ} {v : ℕ → ℂ}
    (hm3 : 3 ≤ m)
    (hedge : ∀ k, IsHullEdge T (v k) (v (k + 1)))
    (hper : ∀ k, v (k + m) = v k)
    (hdist : ∀ i j, i < m → j < m → v i = v j → i = j)
    (hang0 : ∀ k, 1 ≤ k → k < m - 1 →
      EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) =
        Complex.arg (v (k + 1) - v 0) - Complex.arg (v k - v 0))
    (hang0_tot : EuclideanGeometry.angle (ofC (v 1)) (ofC (v 0)) (ofC (v (m - 1))) =
      Complex.arg (v (m - 1) - v 0) - Complex.arg (v 1 - v 0)) :
    ∑ k ∈ Finset.Icc 1 m, EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) =
      ((m - 2 : ℕ) : ℝ) * Real.pi := by
  have htri : ∀ k ∈ Finset.Icc 1 (m - 2),
      EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) +
      EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))) +
      EuclideanGeometry.angle (ofC (v 0)) (ofC (v (k + 1))) (ofC (v k)) = Real.pi := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ m - 2 := (Finset.mem_Icc.mp hk).2
    have hne : ofC (v k) ≠ ofC (v 0) := fun h => by
      have := hdist k 0 (by omega) (by omega) (ofC_inj h); omega
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (ofC (v (k + 1))) hne
    rw [EuclideanGeometry.angle_comm (ofC (v (k + 1))) (ofC (v 0)) (ofC (v k))] at hsum
    rw [EuclideanGeometry.angle_comm (ofC (v k)) (ofC (v (k + 1))) (ofC (v 0))] at hsum
    linarith
  have htot_tri : ∑ k ∈ Finset.Icc 1 (m - 2),
      (EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) +
       EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))) +
       EuclideanGeometry.angle (ofC (v 0)) (ofC (v (k + 1))) (ofC (v k))) =
      ((m - 2 : ℕ) : ℝ) * Real.pi := by
    rw [Finset.sum_congr rfl htri, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsum1 : ∑ k ∈ Finset.Icc 1 (m - 2),
      EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) =
      EuclideanGeometry.angle (ofC (v (m - 1))) (ofC (v m)) (ofC (v (m + 1))) := by
    have hstep : ∀ r, 1 ≤ r →
        ∑ k ∈ Finset.Icc 1 r, (Complex.arg (v (k + 1) - v 0) - Complex.arg (v k - v 0)) =
        Complex.arg (v (r + 1) - v 0) - Complex.arg (v 1 - v 0) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp
        · have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hrpos]
          ring
    have heq : ∑ k ∈ Finset.Icc 1 (m - 2),
        EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) =
        ∑ k ∈ Finset.Icc 1 (m - 2), (Complex.arg (v (k + 1) - v 0) - Complex.arg (v k - v 0)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hang0 k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
    rw [heq, hstep (m - 2) (by omega), show m - 2 + 1 = m - 1 by omega, ← hang0_tot]
    have hvm : v m = v 0 := by simpa using hper 0
    have hvm1 : v (m + 1) = v 1 := by simpa [add_comm] using hper 1
    rw [hvm, hvm1, EuclideanGeometry.angle_comm]
  have hsplit_v : ∀ k, 2 ≤ k → k ≤ m - 2 →
      EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))) +
      EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k - 1))) =
      EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) := by
    intro k hk2 hkm2
    have hk_ne_0 : v k ≠ v 0 := fun h => by have := hdist k 0 (by omega) (by omega) h; omega
    have hk_ne_p : v k ≠ v (k + 1) := (hedge k).2.2.1
    have hk_ne_m : v k ≠ v (k - 1) := by
      have := (hedge (k - 1)).2.2.1
      rw [show k - 1 + 1 = k by omega] at this
      exact this.symm
    have hm_ne_0 : v (k - 1) ≠ v 0 := fun h => by have := hdist (k - 1) 0 (by omega) (by omega) h; omega
    have hp_ne_0 : v (k + 1) ≠ v 0 := fun h => by have := hdist (k + 1) 0 (by omega) (by omega) h; omega
    have hm_ne_p : v (k - 1) ≠ v (k + 1) := fun h => by have := hdist (k - 1) (k + 1) (by omega) (by omega) h; omega
    set d := v (k + 1) - v k
    have hd : d ≠ 0 := sub_ne_zero.mpr hk_ne_p.symm
    have he_prev : IsHullEdge T (v (k - 1)) (v k) := by
      have := hedge (k - 1); rwa [show k - 1 + 1 = k by omega] at this
    have he_curr : IsHullEdge T (v k) (v (k + 1)) := hedge k
    have hcr1 : 0 < crossC d (v 0 - v k) :=
      lt_of_le_of_ne (he_curr.2.2.2 (v 0) (hedge 0).1)
        (Ne.symm (hnc (v k) he_curr.1 (v (k + 1)) he_curr.2.1 (v 0) (hedge 0).1 hk_ne_p hp_ne_0 hk_ne_0))
    have hcr2 : 0 < crossC (v 0 - v k) (v (k - 1) - v k) := by
      have h1 : 0 < crossC (v k - v (k - 1)) (v 0 - v (k - 1)) :=
        lt_of_le_of_ne (he_prev.2.2.2 (v 0) (hedge 0).1)
          (Ne.symm (hnc (v (k - 1)) he_prev.1 (v k) he_prev.2.1 (v 0) (hedge 0).1 he_prev.2.2.1 hk_ne_0 hm_ne_0))
      have : crossC (v 0 - v k) (v (k - 1) - v k) = crossC (v k - v (k - 1)) (v 0 - v (k - 1)) := by
        simp [crossC]; ring
      linarith
    have hcr3 : 0 < crossC d (v (k - 1) - v k) :=
      lt_of_le_of_ne (he_curr.2.2.2 (v (k - 1)) he_prev.1)
        (Ne.symm (hnc (v k) he_curr.1 (v (k + 1)) he_curr.2.1 (v (k - 1)) he_prev.1 hk_ne_p hm_ne_p.symm hk_ne_m))
    have hb1 := (arg_pos_and_lt_pi_iff_cross_pos hd (sub_ne_zero.mpr hk_ne_0.symm)).mpr hcr1
    have hb3 := (arg_pos_and_lt_pi_iff_cross_pos hd (sub_ne_zero.mpr hk_ne_m.symm)).mpr hcr3
    have hdiv : ((v (k - 1) - v k) / d) / ((v 0 - v k) / d) = (v (k - 1) - v k) / (v 0 - v k) :=
      div_div_div_cancel_right₀ hd _ _
    have hsub : Complex.arg ((v (k - 1) - v k) / (v 0 - v k)) =
        Complex.arg ((v (k - 1) - v k) / d) - Complex.arg ((v 0 - v k) / d) := by
      rw [← hdiv]
      exact arg_div_eq_sub (div_ne_zero (sub_ne_zero.mpr hk_ne_0.symm) hd)
        (div_ne_zero (sub_ne_zero.mpr hk_ne_m.symm) hd) (by linarith) (by linarith)
    rw [EuclideanGeometry.angle_comm (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))),
        EuclideanGeometry.angle_comm (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1)))]
    rw [eangle_eq_arg_div_of_cross_nonneg (fun h => hk_ne_p (ofC_inj h).symm)
          (fun h => hk_ne_0 (ofC_inj h).symm) (by simpa [toC_ofC] using le_of_lt hcr1),
        eangle_eq_arg_div_of_cross_nonneg (fun h => hk_ne_0 (ofC_inj h).symm)
          (fun h => hk_ne_m (ofC_inj h).symm) (by simpa [toC_ofC] using le_of_lt hcr2),
        eangle_eq_arg_div_of_cross_nonneg (fun h => hk_ne_p (ofC_inj h).symm)
          (fun h => hk_ne_m (ofC_inj h).symm) (by simpa [toC_ofC] using le_of_lt hcr3),
        toC_ofC, toC_ofC, toC_ofC, toC_ofC, hsub]
    ring
  have hsum23 : ∑ k ∈ Finset.Icc 1 (m - 2),
      (EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))) +
       EuclideanGeometry.angle (ofC (v 0)) (ofC (v (k + 1))) (ofC (v k))) =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) := by
    rw [Finset.sum_add_distrib]
    have hIcc_l : Finset.Icc 1 (m - 2) = insert 1 (Finset.Icc 2 (m - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_r : Finset.Icc 1 (m - 1) = insert 1 (insert (m - 1) (Finset.Icc 2 (m - 2))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshift : ∑ k ∈ Finset.Icc 1 (m - 2),
        EuclideanGeometry.angle (ofC (v 0)) (ofC (v (k + 1))) (ofC (v k)) =
        ∑ k ∈ Finset.Icc 2 (m - 1),
        EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k - 1))) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; refine ⟨b - 1, ?_, by simp only [Finset.mem_Icc] at hb; omega⟩
        simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro k _; simp
    have hIcc_2 : Finset.Icc 2 (m - 1) = insert (m - 1) (Finset.Icc 2 (m - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hshift, hIcc_l, hIcc_2, hIcc_r,
        Finset.sum_insert (by simp),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hmid : ∑ x ∈ Finset.Icc 2 (m - 2),
        EuclideanGeometry.angle (ofC (v 0)) (ofC (v x)) (ofC (v (x + 1))) +
        ∑ x ∈ Finset.Icc 2 (m - 2),
        EuclideanGeometry.angle (ofC (v 0)) (ofC (v x)) (ofC (v (x - 1))) =
        ∑ x ∈ Finset.Icc 2 (m - 2),
        EuclideanGeometry.angle (ofC (v (x - 1))) (ofC (v x)) (ofC (v (x + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x hx => hsplit_v x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)
    have hm_end : EuclideanGeometry.angle (ofC (v 0)) (ofC (v (m - 1))) (ofC (v (m - 1 - 1))) =
        EuclideanGeometry.angle (ofC (v (m - 1 - 1))) (ofC (v (m - 1))) (ofC (v (m - 1 + 1))) := by
      have hvm : v (m - 1 + 1) = v 0 := by rw [show m - 1 + 1 = m by omega]; simpa using hper 0
      rw [hvm, EuclideanGeometry.angle_comm]
    linarith
  have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hsplit_tot : ∑ k ∈ Finset.Icc 1 (m - 2),
      (EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1))) +
       EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))) +
       EuclideanGeometry.angle (ofC (v 0)) (ofC (v (k + 1))) (ofC (v k))) =
      (∑ k ∈ Finset.Icc 1 (m - 2),
        EuclideanGeometry.angle (ofC (v k)) (ofC (v 0)) (ofC (v (k + 1)))) +
      (∑ k ∈ Finset.Icc 1 (m - 2),
        (EuclideanGeometry.angle (ofC (v 0)) (ofC (v k)) (ofC (v (k + 1))) +
         EuclideanGeometry.angle (ofC (v 0)) (ofC (v (k + 1))) (ofC (v k)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith

/-! ### Part 3: Equality implies Regular Polygon -/

lemma regular_polygon_of_hull_eq {S : Finset P2} {T : Finset ℂ} (hT : T = S.image toC)
    {n : ℕ} (hn : 3 ≤ n) (hcard : S.card = n) (hnc : NoCollinear T)
    (hmin : OMA.S_mo_297137.smallestAngle S = Real.pi / n)
    {v : ℕ → ℂ}
    (hedge : ∀ k, IsHullEdge T (v k) (v (k + 1)))
    (hper : ∀ k, v (k + n) = v k)
    (hdist : ∀ i j, i < n → j < n → v i = v j → i = j)
    (hθ : ∀ k ∈ Finset.Icc 1 n,
      EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) =
        ((n - 2 : ℕ) : ℝ) * (Real.pi / n)) :
    OMA.S_mo_297137.IsRegularPolygon n S := by
  have hper_mul : ∀ q r, v (r + q * n) = v r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [show r + (q + 1) * n = (r + q * n) + n by ring, hper, ih]
  have hθ_all : ∀ k, EuclideanGeometry.angle (ofC (v k)) (ofC (v (k + 1))) (ofC (v (k + 2))) =
      ((n - 2 : ℕ) : ℝ) * (Real.pi / n) := by
    intro k
    set r := (k + 1) % n
    set q := (k + 1) / n
    have hr : r < n := Nat.mod_lt _ (by omega)
    have hdivmod : q * n + r = k + 1 := by
      have := Nat.div_add_mod (k + 1) n
      dsimp [q, r]; linarith
    by_cases hr0 : r = 0
    · have hqn : q * n = k + 1 := by rw [hr0, add_zero] at hdivmod; exact hdivmod
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := Nat.eq_zero_of_not_pos hq0
        rw [this, zero_mul] at hqn; omega
      have hstep : (q - 1) * n + n = q * n := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hq1)]
      have h1 : v k = v (n - 1) := by
        rw [show k = (n - 1) + (q - 1) * n by omega, hper_mul]
      have h2 : v (k + 1) = v n := by
        rw [show k + 1 = n + (q - 1) * n by omega, hper_mul]
      have h3 : v (k + 2) = v (n + 1) := by
        rw [show k + 2 = (n + 1) + (q - 1) * n by omega, hper_mul]
      rw [h1, h2, h3]
      exact hθ n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    · have h1 : v k = v (r - 1) := by
        rw [show k = (r - 1) + q * n by omega, hper_mul]
      have h2 : v (k + 1) = v r := by
        rw [show k + 1 = r + q * n by omega, hper_mul]
      have h3 : v (k + 2) = v (r + 1) := by
        rw [show k + 2 = (r + 1) + q * n by omega, hper_mul]
      rw [h1, h2, h3]
      exact hθ r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hdist_shift : ∀ k a b, a < n → b < n → v (k + a) = v (k + b) → a = b := by
    intro k a b ha hb heq
    have hmod : ∀ x, v x = v (x % n) := fun x => by
      conv_lhs => rw [← Nat.mod_add_div x n, mul_comm, hper_mul]
    rw [hmod (k + a), hmod (k + b)] at heq
    have hm : (k + a) % n = (k + b) % n :=
      hdist ((k + a) % n) ((k + b) % n) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    have hmeq : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' k hm
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmeq
    exact hmeq
  have hsub_angles : ∀ k,
      EuclideanGeometry.angle (ofC (v (k + 1))) (ofC (v k)) (ofC (v (k + 2))) = Real.pi / n ∧
      EuclideanGeometry.angle (ofC (v (k + n - 2))) (ofC (v k)) (ofC (v (k + n - 1))) = Real.pi / n := by
    intro k
    set d := v (k + 1) - v k
    have hd : d ≠ 0 := sub_ne_zero.mpr (hedge k).2.2.1.symm
    let β : ℕ → ℝ := fun j => Complex.arg ((v (k + j) - v k) / d)
    have hβ1 : β 1 = 0 := by simp [β, d, div_self hd]
    have hβ_mem : ∀ j, 1 ≤ j → j ≤ n - 1 → 0 ≤ β j ∧ β j < Real.pi := by
      intro j hj1 hjn
      by_cases hj : j = 1
      · subst hj; rw [hβ1]; exact ⟨le_rfl, Real.pi_pos⟩
      have hne0 : v (k + j) ≠ v k := fun h => by
        have := hdist_shift k j 0 (by omega) (by omega) (by simpa using h); omega
      have hne1 : v (k + j) ≠ v (k + 1) := fun h => by
        have := hdist_shift k j 1 (by omega) (by omega) h; omega
      have hcr : 0 < crossC d (v (k + j) - v k) :=
        lt_of_le_of_ne ((hedge k).2.2.2 (v (k + j)) (hedge (k + j)).1)
          (Ne.symm (hnc (v k) (hedge k).1 (v (k + 1)) (hedge k).2.1 (v (k + j)) (hedge (k + j)).1
            (hedge k).2.2.1 hne1.symm hne0.symm))
      have hb := (arg_pos_and_lt_pi_iff_cross_pos hd (sub_ne_zero.mpr hne0)).mpr hcr
      exact ⟨le_of_lt hb.1, hb.2⟩
    have hβ_last : β (n - 1) = ((n - 2 : ℕ) : ℝ) * (Real.pi / n) := by
      have hne_m : v (k + (n - 1)) ≠ v k := fun h => by
        have := hdist_shift k (n - 1) 0 (by omega) (by omega) (by simpa using h); omega
      have hcr : 0 ≤ crossC d (v (k + (n - 1)) - v k) := (hedge k).2.2.2 _ (hedge _).1
      have hang : β (n - 1) = EuclideanGeometry.angle (ofC (v (k + 1))) (ofC (v k)) (ofC (v (k + (n - 1)))) := by
        rw [eangle_eq_arg_div_of_cross_nonneg (fun h => (hedge k).2.2.1 (ofC_inj h).symm)
            (fun h => hne_m (ofC_inj h)) (by simpa [toC_ofC] using hcr),
            toC_ofC, toC_ofC, toC_ofC]
      rw [hang, EuclideanGeometry.angle_comm]
      have h1 : v k = v (k + (n - 1) + 1) := by
        rw [show k + (n - 1) + 1 = k + n by omega, hper]
      have h2 : v (k + 1) = v (k + (n - 1) + 2) := by
        rw [show k + (n - 1) + 2 = (k + 1) + n by omega, hper]
      rw [h1, h2]
      exact hθ_all (k + (n - 1))
    have hgap_eq : ∀ j, 1 ≤ j → j ≤ n - 2 →
        EuclideanGeometry.angle (ofC (v (k + j))) (ofC (v k)) (ofC (v (k + (j + 1)))) =
          β (j + 1) - β j := by
      intro j hj1 hjn
      have hnej : v (k + j) ≠ v k := fun h => by
        have := hdist_shift k j 0 (by omega) (by omega) (by simpa using h); omega
      have hnej1 : v (k + (j + 1)) ≠ v k := fun h => by
        have := hdist_shift k (j + 1) 0 (by omega) (by omega) (by simpa using h); omega
      have hej : IsHullEdge T (v (k + j)) (v (k + (j + 1))) := by
        simpa [add_assoc] using hedge (k + j)
      have hcr : 0 < crossC (v (k + j) - v k) (v (k + (j + 1)) - v k) := by
        have h1 : 0 < crossC (v (k + (j + 1)) - v (k + j)) (v k - v (k + j)) :=
          lt_of_le_of_ne (hej.2.2.2 (v k) (hedge k).1)
            (Ne.symm (hnc (v (k + j)) hej.1 (v (k + (j + 1))) hej.2.1 (v k) (hedge k).1
              hej.2.2.1 hnej1 hnej))
        have : crossC (v (k + j) - v k) (v (k + (j + 1)) - v k) =
            crossC (v (k + (j + 1)) - v (k + j)) (v k - v (k + j)) := by simp [crossC]; ring
        linarith
      have hbm1 := hβ_mem j hj1 (by omega)
      have hbm2 := hβ_mem (j + 1) (by omega) (by omega)
      have hdiv : ((v (k + (j + 1)) - v k) / d) / ((v (k + j) - v k) / d) =
          (v (k + (j + 1)) - v k) / (v (k + j) - v k) := div_div_div_cancel_right₀ hd _ _
      have hsub : Complex.arg ((v (k + (j + 1)) - v k) / (v (k + j) - v k)) = β (j + 1) - β j := by
        rw [← hdiv]
        exact arg_div_eq_sub (div_ne_zero (sub_ne_zero.mpr hnej) hd)
          (div_ne_zero (sub_ne_zero.mpr hnej1) hd) (by linarith) (by linarith)
      rw [eangle_eq_arg_div_of_cross_nonneg (fun h => hnej (ofC_inj h))
          (fun h => hnej1 (ofC_inj h)) (by simpa [toC_ofC] using le_of_lt hcr),
          toC_ofC, toC_ofC, toC_ofC, hsub]
    have hgap_ge : ∀ j ∈ Finset.Icc 1 (n - 2), Real.pi / n ≤ β (j + 1) - β j := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjn := (Finset.mem_Icc.mp hj).2
      rw [← hgap_eq j hj1 hjn, ← hmin]
      have memS : ∀ z ∈ T, ofC z ∈ S := by
        intro z hz; rw [hT] at hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; rwa [ofC_toC]
      have hnej : v (k + j) ≠ v k := fun h => by
        have := hdist_shift k j 0 (by omega) (by omega) (by simpa using h); omega
      have hnej1 : v (k + (j + 1)) ≠ v k := fun h => by
        have := hdist_shift k (j + 1) 0 (by omega) (by omega) (by simpa using h); omega
      have hej : IsHullEdge T (v (k + j)) (v (k + (j + 1))) := by
        simpa [add_assoc] using hedge (k + j)
      have hne_jj1 : v (k + j) ≠ v (k + (j + 1)) := hej.2.2.1
      exact smallestAngle_le_of_triple (memS _ (hedge _).1) (memS _ (hedge _).1) (memS _ (hedge _).1)
        (fun h => hnej (ofC_inj h)) (fun h => hnej1 (ofC_inj h).symm) (fun h => hne_jj1 (ofC_inj h))
    have htele : ∑ j ∈ Finset.Icc 1 (n - 2), (β (j + 1) - β j) = β (n - 1) - β 1 := by
      have hstep : ∀ r, 1 ≤ r → ∑ j ∈ Finset.Icc 1 r, (β (j + 1) - β j) = β (r + 1) - β 1 := by
        intro r hr; induction r with
        | zero => omega
        | succ r ih =>
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · simp
          · have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hrpos]
            ring
      rw [hstep (n - 2) (by omega), show n - 2 + 1 = n - 1 by omega]
    have hsum_eq : ∑ j ∈ Finset.Icc 1 (n - 2), (β (j + 1) - β j) =
        ∑ _j ∈ Finset.Icc 1 (n - 2), (Real.pi / n) := by
      rw [htele, hβ_last, hβ1, sub_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hall_eq : ∀ j ∈ Finset.Icc 1 (n - 2), β (j + 1) - β j = Real.pi / n := by
      intro j hj
      have hle_sum := Finset.sum_eq_sum_iff_of_le (s := Finset.Icc 1 (n - 2))
        (f := fun _ => Real.pi / n) (g := fun j => β (j + 1) - β j) hgap_ge
      exact (hle_sum.mp hsum_eq.symm j hj).symm
    constructor
    · rw [hgap_eq 1 le_rfl (by omega)]
      exact hall_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · have h1 : k + n - 2 = k + (n - 2) := by omega
      have h2 : k + n - 1 = k + ((n - 2) + 1) := by omega
      rw [h1, h2, hgap_eq (n - 2) (by omega) le_rfl]
      exact hall_eq (n - 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let e : ℕ → ℂ := fun k => v (k + 1) - v k
  have he_ne : ∀ k, e k ≠ 0 := fun k => sub_ne_zero.mpr (hedge k).2.2.1.symm
  have he_norm : ∀ k, ‖e (k + 1)‖ = ‖e k‖ := by
    intro k
    have h1 := (hsub_angles k).1
    have h2_raw := (hsub_angles (k + 2)).2
    have h2 : EuclideanGeometry.angle (ofC (v k)) (ofC (v (k + 2))) (ofC (v (k + 1))) = Real.pi / n := by
      have ha : v (k + 2 + n - 2) = v k := by rw [show k + 2 + n - 2 = k + n by omega, hper]
      have hb : v (k + 2 + n - 1) = v (k + 1) := by
        rw [show k + 2 + n - 1 = (k + 1) + n by omega, hper]
      rwa [ha, hb] at h2_raw
    have hne_02 : v (k + 2) ≠ v k := fun h => by
      have := hdist_shift k 2 0 (by omega) (by omega) (by simpa using h); omega
    have hcr : 0 < crossC (e k) (e (k + 1)) := by
      have hc : 0 < crossC (v (k + 1) - v k) (v (k + 2) - v k) :=
        lt_of_le_of_ne ((hedge k).2.2.2 (v (k + 2)) (hedge (k + 2)).1)
          (Ne.symm (hnc (v k) (hedge k).1 (v (k + 1)) (hedge k).2.1 (v (k + 2)) (hedge (k + 2)).1
            (hedge k).2.2.1 (hedge (k + 1)).2.2.1 hne_02.symm))
      have : crossC (e k) (e (k + 1)) = crossC (v (k + 1) - v k) (v (k + 2) - v k) := by
        dsimp [e]; simp [crossC]; ring
      linarith
    have hsum_e : v (k + 2) - v k = e k + e (k + 1) := by dsimp [e]; ring
    have hne_sum : e k + e (k + 1) ≠ 0 := by rw [← hsum_e]; exact sub_ne_zero.mpr hne_02
    have hcr1 : crossC (e k) (e k + e (k + 1)) = crossC (e k) (e (k + 1)) := by simp [crossC]; ring
    have hcr2 : crossC (-(e k + e (k + 1))) (-(e (k + 1))) = crossC (e k) (e (k + 1)) := by
      simp [crossC]; ring
    have hang1 : Complex.arg ((e k + e (k + 1)) / e k) = Real.pi / n := by
      rw [← h1, eangle_eq_arg_div_of_cross_nonneg (fun h => (hedge k).2.2.1 (ofC_inj h).symm)
          (fun h => hne_02 (ofC_inj h)) (by rw [toC_ofC, toC_ofC, toC_ofC, hsum_e, hcr1]; exact le_of_lt hcr),
          toC_ofC, toC_ofC, toC_ofC, hsum_e]
    have hang2 : Complex.arg ((-(e (k + 1))) / (-(e k + e (k + 1)))) = Real.pi / n := by
      have ha : toC (ofC (v k)) - toC (ofC (v (k + 2))) = -(e k + e (k + 1)) := by
        rw [toC_ofC, toC_ofC]; dsimp [e]; ring
      have hb : toC (ofC (v (k + 1))) - toC (ofC (v (k + 2))) = -(e (k + 1)) := by
        rw [toC_ofC, toC_ofC]; dsimp [e]; ring
      rw [← h2, eangle_eq_arg_div_of_cross_nonneg (fun h => hne_02 (ofC_inj h).symm)
          (fun h => (hedge (k + 1)).2.2.1 (ofC_inj h)) (by rw [ha, hb, hcr2]; exact le_of_lt hcr),
          ha, hb]
    have hsin1 := sin_arg_div (he_ne k) hne_sum
    have hsin2 := sin_arg_div (neg_ne_zero.mpr hne_sum) (neg_ne_zero.mpr (he_ne (k + 1)))
    rw [hang1, hcr1] at hsin1
    rw [hang2, hcr2, norm_neg, norm_neg] at hsin2
    have heq_div : crossC (e k) (e (k + 1)) / (‖e k‖ * ‖e k + e (k + 1)‖) =
        crossC (e k) (e (k + 1)) / (‖e k + e (k + 1)‖ * ‖e (k + 1)‖) := by linarith
    have h1' : ‖e k‖ * ‖e k + e (k + 1)‖ = ‖e k + e (k + 1)‖ * ‖e (k + 1)‖ := by
      have hc0 : crossC (e k) (e (k + 1)) ≠ 0 := ne_of_gt hcr
      have hd1 : ‖e k‖ * ‖e k + e (k + 1)‖ ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.mpr (he_ne k)) (norm_ne_zero_iff.mpr hne_sum)
      have hd2 : ‖e k + e (k + 1)‖ * ‖e (k + 1)‖ ≠ 0 :=
        mul_ne_zero (norm_ne_zero_iff.mpr hne_sum) (norm_ne_zero_iff.mpr (he_ne (k + 1)))
      have := (div_eq_div_iff hd1 hd2).mp heq_div
      exact mul_left_cancel₀ hc0 (by linarith)
    have hns0 : ‖e k + e (k + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr hne_sum
    exact (mul_right_cancel₀ hns0 (by linarith)).symm
  have he_rot : ∀ k, e (k + 1) = e k * Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    intro k
    have hcr : 0 < crossC (e k) (e (k + 1)) := by
      have hne_02 : v (k + 2) ≠ v k := fun h => by
        have := hdist_shift k 2 0 (by omega) (by omega) (by simpa using h); omega
      have hc : 0 < crossC (v (k + 1) - v k) (v (k + 2) - v k) :=
        lt_of_le_of_ne ((hedge k).2.2.2 (v (k + 2)) (hedge (k + 2)).1)
          (Ne.symm (hnc (v k) (hedge k).1 (v (k + 1)) (hedge k).2.1 (v (k + 2)) (hedge (k + 2)).1
            (hedge k).2.2.1 (hedge (k + 1)).2.2.1 hne_02.symm))
      have : crossC (e k) (e (k + 1)) = crossC (v (k + 1) - v k) (v (k + 2) - v k) := by
        dsimp [e]; simp [crossC]; ring
      linarith
    have hsum_pi := arg_add_pi_of_cross_pos (he_ne k) (he_ne (k + 1)) hcr
    have harg_int : Complex.arg (-(e k) / e (k + 1)) = ((n - 2 : ℕ) : ℝ) * (Real.pi / n) := by
      have ha : toC (ofC (v (k + 2))) - toC (ofC (v (k + 1))) = e (k + 1) := by
        rw [toC_ofC, toC_ofC]
      have hb : toC (ofC (v k)) - toC (ofC (v (k + 1))) = -(e k) := by
        rw [toC_ofC, toC_ofC]; dsimp [e]; ring
      have hcr2 : 0 ≤ crossC (e (k + 1)) (-(e k)) := by
        have : crossC (e (k + 1)) (-(e k)) = crossC (e k) (e (k + 1)) := by simp [crossC]; ring
        linarith
      rw [← hθ_all k, EuclideanGeometry.angle_comm,
          eangle_eq_arg_div_of_cross_nonneg (fun h => (hedge (k + 1)).2.2.1 (ofC_inj h).symm)
            (fun h => (hedge k).2.2.1 (ofC_inj h)) (by rw [ha, hb]; exact hcr2), ha, hb]
    have harg_turn : Complex.arg (e (k + 1) / e k) = 2 * Real.pi / n := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      rw [harg_int, hcast] at hsum_pi
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0] at hsum_pi ⊢
      linarith
    have hnorm_div : ‖e (k + 1) / e k‖ = 1 := by
      rw [norm_div, he_norm k, div_self (norm_ne_zero_iff.mpr (he_ne k))]
    have hdiv_eq : e (k + 1) / e k = Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.norm_mul_exp_arg_mul_I (e (k + 1) / e k), hnorm_div, harg_turn]
      simp
    rw [mul_comm]
    exact (div_eq_iff (he_ne k)).mp hdiv_eq
  have he_formula : ∀ k, e k = e 0 * Complex.exp (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [he_rot k, ih, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
      (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
  set r : ℝ := ‖e 0‖ / (2 * Real.sin (Real.pi / n))
  have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr (he_ne 0)) (mul_pos two_pos hsin_pos)
  set φ : ℝ := Complex.arg (e 0) - Real.pi / 2 - Real.pi / n
  set cC : ℂ := v 0 - (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hv_formula : ∀ k : ℕ,
      v k = cC + (r : ℂ) * Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
    intro k
    induction k with
    | zero => simp [cC]
    | succ k ih =>
      have hstep : v (k + 1) = v k + e k := by dsimp [e]; ring
      rw [hstep, ih, he_formula k, add_assoc]
      congr 1
      have he0 : e 0 = (‖e 0‖ : ℂ) * Complex.exp ((Complex.arg (e 0) : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I (e 0)).symm
      have hdiff_exp : Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) - 1 =
          ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) *
          Complex.exp (((Real.pi / 2 + Real.pi / n : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext
        · rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
          rw [show 2 * Real.pi / n = 2 * (Real.pi / n) by ring, Real.cos_two_mul',
              Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi / n)]
        · rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
          rw [show 2 * Real.pi / n = 2 * (Real.pi / n) by ring, Real.sin_two_mul,
              Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
      have hfactor : (r : ℂ) * Complex.exp (((φ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I) -
          (r : ℂ) * Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) =
          e 0 * Complex.exp (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
        have hexp_split : Complex.exp (((φ + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / n : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp_split, ← mul_sub, ← mul_sub_one, hdiff_exp]
        have hr_mul : (r : ℂ) * ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) = (‖e 0‖ : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; dsimp [r]; field_simp [hsin_pos.ne']
        calc (r : ℂ) * (Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.sin (Real.pi / n) : ℝ) : ℂ) *
                Complex.exp (((Real.pi / 2 + Real.pi / n : ℝ) : ℂ) * Complex.I)))
            = ((r : ℂ) * ((2 * Real.sin (Real.pi / n) : ℝ) : ℂ)) *
              (Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((Real.pi / 2 + Real.pi / n : ℝ) : ℂ) * Complex.I)) := by ring
          _ = (‖e 0‖ : ℂ) * Complex.exp (((Complex.arg (e 0) + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
              rw [hr_mul, ← Complex.exp_add]; congr 2; dsimp [φ]; push_cast; ring
          _ = e 0 * Complex.exp (((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
              conv_rhs => rw [he0, mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
      linear_combination -hfactor
  refine ⟨ofC cC, r, φ, hr_pos, ?_⟩
  let g : Fin n → P2 := fun k =>
    ofC cC + r • !₂[Real.cos (φ + 2 * Real.pi * (k : ℝ) / n),
                     Real.sin (φ + 2 * Real.pi * (k : ℝ) / n)]
  have hg_eq : ∀ k : Fin n, g k = ofC (v k.1) := by
    intro k
    dsimp only [g]
    rw [hv_formula k.1, ofC_add, ofC_real_mul]
    congr 2
    ext i
    fin_cases i
    · change Real.cos (φ + 2 * Real.pi * (k : ℝ) / n) =
        (Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I)).re
      rw [Complex.exp_ofReal_mul_I_re]
    · change Real.sin (φ + 2 * Real.pi * (k : ℝ) / n) =
        (Complex.exp (((φ + 2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im]
  have hsub : Finset.univ.image g ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [hg_eq k]
    have hvT : v k.1 ∈ T := (hedge k.1).1
    rw [hT] at hvT
    rcases Finset.mem_image.mp hvT with ⟨p, hp, hpk⟩
    rw [← hpk, ofC_toC]; exact hp
  have hginj : Function.Injective g := fun a b h => by
    rw [hg_eq a, hg_eq b] at h
    exact Fin.ext (hdist a.1 b.1 a.isLt b.isLt (ofC_inj h))
  have hcard_eq : (Finset.univ.image g).card = S.card := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_fin, hcard]
  have hfin_eq : Finset.univ.image g = S := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  rw [← hfin_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- Combined upper bound and equality characterization. -/
lemma upper_and_equality {n : ℕ} (hn : 3 ≤ n) (S : Finset P2) (hcard : S.card = n) :
    OMA.S_mo_297137.smallestAngle S ≤ Real.pi / n ∧
    (OMA.S_mo_297137.smallestAngle S = Real.pi / n → OMA.S_mo_297137.IsRegularPolygon n S) := by
  let T : Finset ℂ := S.image toC
  have hTcard : T.card = n := by rw [Finset.card_image_of_injective _ toC_inj, hcard]
  by_cases hnc : NoCollinear T
  · obtain ⟨m, v, hm3, hm_le, hedge, hper, hdist, hang0, hang0_tot⟩ :=
      exists_hull_cycle (by omega : 3 ≤ T.card) hnc
    have hsum_ang := sum_hull_interior_angles hnc hm3 hedge hper hdist hang0 hang0_tot
    have hwedge : ∀ k ∈ Finset.Icc 1 m,
        ((n - 2 : ℕ) : ℝ) * OMA.S_mo_297137.smallestAngle S ≤
        EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkm := (Finset.mem_Icc.mp hk).2
      have h1 : IsHullEdge T (v (k - 1)) (v k) := by
        have := hedge (k - 1); rwa [show k - 1 + 1 = k by omega] at this
      have h2 : IsHullEdge T (v k) (v (k + 1)) := hedge k
      have hne : v (k - 1) ≠ v (k + 1) := by
        by_cases hkm' : k = m
        · rw [hkm']
          have hvm1 : v (m + 1) = v 1 := by simpa [add_comm] using hper 1
          rw [hvm1]
          intro h; have := hdist (m - 1) 1 (by omega) (by omega) h; omega
        · by_cases hkm2 : k = m - 1
          · rw [hkm2]
            have hvm : v (m - 1 + 1) = v 0 := by rw [show m - 1 + 1 = m by omega]; simpa using hper 0
            rw [hvm]
            intro h; have := hdist (m - 1 - 1) 0 (by omega) (by omega) h; omega
          · intro h; have := hdist (k - 1) (k + 1) (by omega) (by omega) h; omega
      have hw := vertex_wedge_bound rfl hnc h1 h2 hne (by omega)
      rwa [hcard] at hw
    have hsum_le : (m : ℝ) * (((n - 2 : ℕ) : ℝ) * OMA.S_mo_297137.smallestAngle S) ≤
        ((m - 2 : ℕ) : ℝ) * Real.pi := by
      calc (m : ℝ) * (((n - 2 : ℕ) : ℝ) * OMA.S_mo_297137.smallestAngle S)
          = ∑ _k ∈ Finset.Icc 1 m, (((n - 2 : ℕ) : ℝ) * OMA.S_mo_297137.smallestAngle S) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc 1 m,
            EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) :=
            Finset.sum_le_sum hwedge
        _ = ((m - 2 : ℕ) : ℝ) * Real.pi := hsum_ang
    have hmn : m ≤ n := by omega
    have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hm_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hm_pos : (0 : ℝ) < m := by positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hm_le_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hub : OMA.S_mo_297137.smallestAngle S ≤ Real.pi / n := by
      rw [hn_cast, hm_cast] at hsum_le
      have h1 : (m : ℝ) * ((n : ℝ) - 2) * (Real.pi / n) ≥ ((m : ℝ) - 2) * Real.pi := by
        rw [ge_iff_le, show (m : ℝ) * ((n : ℝ) - 2) * (Real.pi / n) =
            ((m : ℝ) * ((n : ℝ) - 2) / n) * Real.pi by ring]
        apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
        rw [le_div_iff₀ hn_pos]
        nlinarith
      have h2 : (m : ℝ) * ((n : ℝ) - 2) * OMA.S_mo_297137.smallestAngle S ≤
          (m : ℝ) * ((n : ℝ) - 2) * (Real.pi / n) := by linarith
      exact le_of_mul_le_mul_left h2 (mul_pos hm_pos hn2_pos)
    refine ⟨hub, fun heq => ?_⟩
    obtain rfl : m = n := by
      rw [heq, hn_cast, hm_cast] at hsum_le
      have hmul : (m : ℝ) * ((n : ℝ) - 2) * Real.pi ≤ ((m : ℝ) - 2) * Real.pi * n := by
        have := mul_le_mul_of_nonneg_right hsum_le hn_pos.le
        have hrew : (m : ℝ) * (((n : ℝ) - 2) * (Real.pi / n)) * n = (m : ℝ) * ((n : ℝ) - 2) * Real.pi := by
          field_simp [hn_pos.ne']
        linarith
      have h2 : (m : ℝ) * ((n : ℝ) - 2) ≤ ((m : ℝ) - 2) * n := by nlinarith [Real.pi_pos]
      have : (n : ℝ) ≤ m := by linarith
      have : n ≤ m := by exact_mod_cast this
      omega
    have hsum_eq : ∑ _k ∈ Finset.Icc 1 m, (((m - 2 : ℕ) : ℝ) * (Real.pi / m)) =
        ∑ k ∈ Finset.Icc 1 m,
          EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) := by
      rw [hsum_ang, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hθ_eq : ∀ k ∈ Finset.Icc 1 m,
        EuclideanGeometry.angle (ofC (v (k - 1))) (ofC (v k)) (ofC (v (k + 1))) =
          ((m - 2 : ℕ) : ℝ) * (Real.pi / m) := by
      intro k hk
      have hwedge' : ∀ j ∈ Finset.Icc 1 m,
          ((m - 2 : ℕ) : ℝ) * (Real.pi / m) ≤
          EuclideanGeometry.angle (ofC (v (j - 1))) (ofC (v j)) (ofC (v (j + 1))) := by
        intro j hj; simpa [heq] using hwedge j hj
      exact ((Finset.sum_eq_sum_iff_of_le hwedge').mp hsum_eq k hk).symm
    exact regular_polygon_of_hull_eq rfl hn hcard hnc heq hedge hper hdist hθ_eq
  · unfold NoCollinear at hnc
    push_neg at hnc
    rcases hnc with ⟨a', ha', b', hb', c', hc', hab', hbc', hac', hcol⟩
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    have hle0 := smallestAngle_eq_zero_of_collinear ha hb hc
      (fun h => hab' (congrArg toC h)) (fun h => hbc' (congrArg toC h))
      (fun h => hac' (congrArg toC h)) hcol
    have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
    exact ⟨le_trans hle0 (le_of_lt hpos), fun heq => by linarith⟩

end MO297137

theorem OMA.solution : type_of% @OMA.S_mo_297137.main := by
  intro n hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨S, hcard, hmin⟩ := MO297137.exists_reg_smallestAngle hn
    exact ⟨S, hcard, hmin⟩
  · rintro θ ⟨S, hcard, rfl⟩
    exact (MO297137.upper_and_equality hn S hcard).1
  · intro S hcard heq
    exact (MO297137.upper_and_equality hn S hcard).2 heq
