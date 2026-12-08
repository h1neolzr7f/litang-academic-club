import OMAStatements.S_mo_443843

namespace MO443843

open LinearMap

/-- Concrete 3-dimensional Lie algebra `sl_2(ℂ)` with basis `(e, h, f)` satisfying
`[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`. -/
structure SL2 where
  e : ℂ
  h : ℂ
  f : ℂ

lemma SL2.ext {x y : SL2} (he : x.e = y.e) (hh : x.h = y.h) (hf : x.f = y.f) : x = y := by
  cases x; cases y; congr

instance : Zero SL2 := ⟨⟨0, 0, 0⟩⟩
instance : Add SL2 := ⟨fun x y => ⟨x.e + y.e, x.h + y.h, x.f + y.f⟩⟩
instance : Neg SL2 := ⟨fun x => ⟨-x.e, -x.h, -x.f⟩⟩
instance : Sub SL2 := ⟨fun x y => ⟨x.e - y.e, x.h - y.h, x.f - y.f⟩⟩
instance : SMul ℂ SL2 := ⟨fun c x => ⟨c * x.e, c * x.h, c * x.f⟩⟩
instance : Bracket SL2 SL2 :=
  ⟨fun x y => ⟨2 * (x.h * y.e - x.e * y.h), x.e * y.f - x.f * y.e, 2 * (x.f * y.h - x.h * y.f)⟩⟩

@[simp] lemma SL2.zero_e : (0 : SL2).e = 0 := rfl
@[simp] lemma SL2.zero_h : (0 : SL2).h = 0 := rfl
@[simp] lemma SL2.zero_f : (0 : SL2).f = 0 := rfl
@[simp] lemma SL2.add_e (x y : SL2) : (x + y).e = x.e + y.e := rfl
@[simp] lemma SL2.add_h (x y : SL2) : (x + y).h = x.h + y.h := rfl
@[simp] lemma SL2.add_f (x y : SL2) : (x + y).f = x.f + y.f := rfl
@[simp] lemma SL2.neg_e (x : SL2) : (-x).e = -x.e := rfl
@[simp] lemma SL2.neg_h (x : SL2) : (-x).h = -x.h := rfl
@[simp] lemma SL2.neg_f (x : SL2) : (-x).f = -x.f := rfl
@[simp] lemma SL2.sub_e (x y : SL2) : (x - y).e = x.e - y.e := rfl
@[simp] lemma SL2.sub_h (x y : SL2) : (x - y).h = x.h - y.h := rfl
@[simp] lemma SL2.sub_f (x y : SL2) : (x - y).f = x.f - y.f := rfl
@[simp] lemma SL2.smul_e (c : ℂ) (x : SL2) : (c • x).e = c * x.e := rfl
@[simp] lemma SL2.smul_h (c : ℂ) (x : SL2) : (c • x).h = c * x.h := rfl
@[simp] lemma SL2.smul_f (c : ℂ) (x : SL2) : (c • x).f = c * x.f := rfl
@[simp] lemma SL2.lie_e (x y : SL2) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma SL2.lie_h (x y : SL2) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma SL2.lie_f (x y : SL2) : ⁅x, y⁆.f = 2 * (x.f * y.h - x.h * y.f) := rfl

instance : AddCommGroup SL2 where
  add_assoc a b c := by apply SL2.ext <;> simp <;> ring
  zero_add a := by apply SL2.ext <;> simp
  add_zero a := by apply SL2.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply SL2.ext <;> simp
  add_comm a b := by apply SL2.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply SL2.ext <;> simp <;> ring

instance : Module ℂ SL2 where
  one_smul a := by apply SL2.ext <;> simp
  mul_smul c d a := by apply SL2.ext <;> simp <;> ring
  smul_zero c := by apply SL2.ext <;> simp
  smul_add c a b := by apply SL2.ext <;> simp <;> ring
  add_smul c d a := by apply SL2.ext <;> simp <;> ring
  zero_smul a := by apply SL2.ext <;> simp

instance : LieRing SL2 where
  add_lie x y z := by apply SL2.ext <;> simp <;> ring
  lie_add x y z := by apply SL2.ext <;> simp <;> ring
  lie_self x := by apply SL2.ext <;> simp <;> ring
  leibniz_lie x y z := by apply SL2.ext <;> simp <;> ring

instance : LieAlgebra ℂ SL2 where
  lie_smul c x y := by apply SL2.ext <;> simp <;> ring

def SL2.E : SL2 := ⟨1, 0, 0⟩
def SL2.H : SL2 := ⟨0, 1, 0⟩
def SL2.F : SL2 := ⟨0, 0, 1⟩

/-- Direct product `sl_2(ℂ) × sl_2(ℂ)`. -/
structure SL2x2 where
  fst : SL2
  snd : SL2

lemma SL2x2.ext {x y : SL2x2} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance : Zero SL2x2 := ⟨⟨0, 0⟩⟩
instance : Add SL2x2 := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg SL2x2 := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub SL2x2 := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : SMul ℂ SL2x2 := ⟨fun c x => ⟨c • x.fst, c • x.snd⟩⟩
instance : Bracket SL2x2 SL2x2 := ⟨fun x y => ⟨⁅x.fst, y.fst⁆, ⁅x.snd, y.snd⁆⟩⟩

@[simp] lemma SL2x2.zero_fst : (0 : SL2x2).fst = 0 := rfl
@[simp] lemma SL2x2.zero_snd : (0 : SL2x2).snd = 0 := rfl
@[simp] lemma SL2x2.add_fst (x y : SL2x2) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma SL2x2.add_snd (x y : SL2x2) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma SL2x2.neg_fst (x : SL2x2) : (-x).fst = -x.fst := rfl
@[simp] lemma SL2x2.neg_snd (x : SL2x2) : (-x).snd = -x.snd := rfl
@[simp] lemma SL2x2.sub_fst (x y : SL2x2) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma SL2x2.sub_snd (x y : SL2x2) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma SL2x2.smul_fst (c : ℂ) (x : SL2x2) : (c • x).fst = c • x.fst := rfl
@[simp] lemma SL2x2.smul_snd (c : ℂ) (x : SL2x2) : (c • x).snd = c • x.snd := rfl
@[simp] lemma SL2x2.lie_fst (x y : SL2x2) : ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := rfl
@[simp] lemma SL2x2.lie_snd (x y : SL2x2) : ⁅x, y⁆.snd = ⁅x.snd, y.snd⁆ := rfl

instance : AddCommGroup SL2x2 where
  add_assoc a b c := by apply SL2x2.ext <;> simp [add_assoc]
  zero_add a := by apply SL2x2.ext <;> simp
  add_zero a := by apply SL2x2.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply SL2x2.ext <;> simp
  add_comm a b := by apply SL2x2.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply SL2x2.ext <;> simp [sub_eq_add_neg]

instance : Module ℂ SL2x2 where
  one_smul a := by apply SL2x2.ext <;> simp
  mul_smul c d a := by apply SL2x2.ext <;> simp [mul_smul]
  smul_zero c := by apply SL2x2.ext <;> simp
  smul_add c a b := by apply SL2x2.ext <;> simp [smul_add]
  add_smul c d a := by apply SL2x2.ext <;> simp [add_smul]
  zero_smul a := by apply SL2x2.ext <;> simp

instance : LieRing SL2x2 where
  add_lie x y z := by apply SL2x2.ext <;> simp [add_lie]
  lie_add x y z := by apply SL2x2.ext <;> simp [lie_add]
  lie_self x := by apply SL2x2.ext <;> simp
  leibniz_lie x y z := by apply SL2x2.ext <;> exact leibniz_lie _ _ _

instance : LieAlgebra ℂ SL2x2 where
  lie_smul c x y := by apply SL2x2.ext <;> simp [lie_smul]

def sl2x2Equiv : SL2x2 ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun x := ![x.fst.e, x.fst.h, x.fst.f, x.snd.e, x.snd.h, x.snd.f]
  invFun v := ⟨⟨v 0, v 1, v 2⟩, ⟨v 3, v 4, v 5⟩⟩
  left_inv x := by apply SL2x2.ext <;> apply SL2.ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    ext i
    fin_cases i <;> rfl

instance : FiniteDimensional ℂ SL2x2 :=
  Module.Finite.equiv sl2x2Equiv.symm

def E1 : SL2x2 := ⟨SL2.E, 0⟩
def H1 : SL2x2 := ⟨SL2.H, 0⟩
def F1 : SL2x2 := ⟨SL2.F, 0⟩
def E2 : SL2x2 := ⟨0, SL2.E⟩
def H2 : SL2x2 := ⟨0, SL2.H⟩
def F2 : SL2x2 := ⟨0, SL2.F⟩

/-! ### Semisimplicity (`radical = ⊥`) -/

private lemma fst_eq_zero_of_abelian_ideal (I : LieIdeal ℂ SL2x2) [hI : IsLieAbelian I]
    (g : SL2x2) (hg : g ∈ I) : g.fst = 0 := by
  by_contra hne
  have hF1 : F1 ∈ I := by
    by_cases he : g.fst.e ≠ 0
    · have h1 : ⁅F1, ⁅F1, g⁆⁆ ∈ I := I.lie_mem (I.lie_mem hg)
      have h2 : (-2 * g.fst.e)⁻¹ • ⁅F1, ⁅F1, g⁆⁆ ∈ I := I.smul_mem _ h1
      convert h2 using 1
      apply SL2x2.ext <;> apply SL2.ext <;> simp [F1, SL2.F]
      field_simp [he]
    · push Not at he
      by_cases hh : g.fst.h ≠ 0
      · have h1 : ⁅F1, g⁆ ∈ I := I.lie_mem hg
        have h2 : (2 * g.fst.h)⁻¹ • ⁅F1, g⁆ ∈ I := I.smul_mem _ h1
        convert h2 using 1
        apply SL2x2.ext <;> apply SL2.ext <;> simp [F1, SL2.F, he]
        field_simp [hh]
      · push Not at hh
        have hf : g.fst.f ≠ 0 := by
          intro hf0
          exact hne (by apply SL2.ext <;> simp [he, hh, hf0])
        have h1 : ⁅H1, g⁆ ∈ I := I.lie_mem hg
        have h2 : (-2 * g.fst.f)⁻¹ • ⁅H1, g⁆ ∈ I := I.smul_mem _ h1
        convert h2 using 1
        apply SL2x2.ext <;> apply SL2.ext <;> simp [H1, F1, SL2.H, SL2.F, he, hh]
        field_simp [hf]
  have hH1 : H1 ∈ I := by
    have h1 : ⁅E1, F1⁆ ∈ I := I.lie_mem hF1
    convert h1 using 1
    apply SL2x2.ext <;> apply SL2.ext <;> simp [E1, H1, F1, SL2.E, SL2.H, SL2.F]
  have hzero : ⁅(⟨H1, hH1⟩ : I), (⟨F1, hF1⟩ : I)⁆ = 0 := hI.trivial _ _
  have hval : ⁅H1, F1⁆ = 0 := congrArg Subtype.val hzero
  have hf := congrArg (fun x : SL2x2 => x.fst.f) hval
  simp [H1, F1, SL2.H, SL2.F] at hf

private lemma snd_eq_zero_of_abelian_ideal (I : LieIdeal ℂ SL2x2) [hI : IsLieAbelian I]
    (g : SL2x2) (hg : g ∈ I) : g.snd = 0 := by
  by_contra hne
  have hF2 : F2 ∈ I := by
    by_cases he : g.snd.e ≠ 0
    · have h1 : ⁅F2, ⁅F2, g⁆⁆ ∈ I := I.lie_mem (I.lie_mem hg)
      have h2 : (-2 * g.snd.e)⁻¹ • ⁅F2, ⁅F2, g⁆⁆ ∈ I := I.smul_mem _ h1
      convert h2 using 1
      apply SL2x2.ext <;> apply SL2.ext <;> simp [F2, SL2.F]
      field_simp [he]
    · push Not at he
      by_cases hh : g.snd.h ≠ 0
      · have h1 : ⁅F2, g⁆ ∈ I := I.lie_mem hg
        have h2 : (2 * g.snd.h)⁻¹ • ⁅F2, g⁆ ∈ I := I.smul_mem _ h1
        convert h2 using 1
        apply SL2x2.ext <;> apply SL2.ext <;> simp [F2, SL2.F, he]
        field_simp [hh]
      · push Not at hh
        have hf : g.snd.f ≠ 0 := by
          intro hf0
          exact hne (by apply SL2.ext <;> simp [he, hh, hf0])
        have h1 : ⁅H2, g⁆ ∈ I := I.lie_mem hg
        have h2 : (-2 * g.snd.f)⁻¹ • ⁅H2, g⁆ ∈ I := I.smul_mem _ h1
        convert h2 using 1
        apply SL2x2.ext <;> apply SL2.ext <;> simp [H2, F2, SL2.H, SL2.F, he, hh]
        field_simp [hf]
  have hH2 : H2 ∈ I := by
    have h1 : ⁅E2, F2⁆ ∈ I := I.lie_mem hF2
    convert h1 using 1
    apply SL2x2.ext <;> apply SL2.ext <;> simp [E2, H2, F2, SL2.E, SL2.H, SL2.F]
  have hzero : ⁅(⟨H2, hH2⟩ : I), (⟨F2, hF2⟩ : I)⁆ = 0 := hI.trivial _ _
  have hval : ⁅H2, F2⁆ = 0 := congrArg Subtype.val hzero
  have hf := congrArg (fun x : SL2x2 => x.snd.f) hval
  simp [H2, F2, SL2.H, SL2.F] at hf

lemma sl2x2_radical_eq_bot : LieAlgebra.radical ℂ SL2x2 = ⊥ := by
  have htriv : LieAlgebra.HasTrivialRadical ℂ SL2x2 := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro I hI
    rw [eq_bot_iff]
    intro g hg
    change g = 0
    exact SL2x2.ext (fst_eq_zero_of_abelian_ideal I g hg) (snd_eq_zero_of_abelian_ideal I g hg)
  exact htriv.radical_eq_bot

/-! ### Maximal unipotent subalgebra `nSub = span(E1, E2)` -/

def nSub : LieSubalgebra ℂ SL2x2 where
  carrier := { g : SL2x2 | g.fst.h = 0 ∧ g.fst.f = 0 ∧ g.snd.h = 0 ∧ g.snd.f = 0 }
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    simp [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3, hx4⟩
    simp [hx1, hx2, hx3, hx4]
  lie_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    simp [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]

lemma E1_mem_nSub : E1 ∈ nSub := by simp [nSub, E1, SL2.E]
lemma E2_mem_nSub : E2 ∈ nSub := by simp [nSub, E2, SL2.E]

private lemma sl2_ad_cube (x v : SL2) :
    ⁅x, ⁅x, ⁅x, v⁆⁆⁆ = (4 * (x.h ^ 2 + x.e * x.f)) • ⁅x, v⁆ := by
  apply SL2.ext <;> simp <;> ring

private lemma pow_eq_zero_c {a : ℂ} {k : ℕ} (h : a ^ k = 0) : a = 0 := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    rw [pow_succ] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact ih h1
    · exact h1

private lemma toEnd_odd_pow_fst (g v : SL2x2) :
    ∀ k : ℕ, (((LieModule.toEnd ℂ SL2x2 SL2x2 g) ^ (2 * k + 1)) v).fst =
      (4 * (g.fst.h ^ 2 + g.fst.e * g.fst.f)) ^ k • ⁅g.fst, v.fst⁆
  | 0 => by simp
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hstep, pow_add, Module.End.mul_apply, pow_two, Module.End.mul_apply]
    simp only [LieModule.toEnd_apply_apply, SL2x2.lie_fst]
    rw [toEnd_odd_pow_fst g v k, lie_smul, lie_smul, sl2_ad_cube, smul_smul, ← pow_succ]

private lemma toEnd_odd_pow_snd (g v : SL2x2) :
    ∀ k : ℕ, (((LieModule.toEnd ℂ SL2x2 SL2x2 g) ^ (2 * k + 1)) v).snd =
      (4 * (g.snd.h ^ 2 + g.snd.e * g.snd.f)) ^ k • ⁅g.snd, v.snd⁆
  | 0 => by simp
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hstep, pow_add, Module.End.mul_apply, pow_two, Module.End.mul_apply]
    simp only [LieModule.toEnd_apply_apply, SL2x2.lie_snd]
    rw [toEnd_odd_pow_snd g v k, lie_smul, lie_smul, sl2_ad_cube, smul_smul, ← pow_succ]

private lemma sl2_det_zero_of_ad_nilp_fst (g : SL2x2)
    (hnilp : IsNilpotent (LieModule.toEnd ℂ SL2x2 SL2x2 g)) :
    g.fst.h ^ 2 + g.fst.e * g.fst.f = 0 := by
  rcases hnilp with ⟨m, hm⟩
  set Δ : ℂ := 4 * (g.fst.h ^ 2 + g.fst.e * g.fst.f)
  by_cases hΔ : Δ = 0
  · dsimp only [Δ] at hΔ
    linear_combination hΔ / 4
  · have hpow : (LieModule.toEnd ℂ SL2x2 SL2x2 g) ^ (2 * m + 1) = 0 := by
      have : 2 * m + 1 = (m + 1) + m := by omega
      rw [this, pow_add, hm, mul_zero]
    have hall : ∀ v : SL2x2, ⁅g.fst, v.fst⁆ = 0 := by
      intro v
      have hv := congrArg (fun f : Module.End ℂ SL2x2 => (f v).fst) hpow
      simp only [LinearMap.zero_apply, SL2x2.zero_fst] at hv
      rw [toEnd_odd_pow_fst] at hv
      rcases smul_eq_zero.mp hv with h0 | h0
      · exact absurd (pow_eq_zero_c h0) hΔ
      · exact h0
    have hE := hall E1
    have hF := hall F1
    have h1 := congrArg SL2.e hE
    have h2 := congrArg SL2.h hE
    have h3 := congrArg SL2.h hF
    simp [E1, F1, SL2.E, SL2.F] at h1 h2 h3
    simp [h1, h2, h3]

private lemma sl2_det_zero_of_ad_nilp_snd (g : SL2x2)
    (hnilp : IsNilpotent (LieModule.toEnd ℂ SL2x2 SL2x2 g)) :
    g.snd.h ^ 2 + g.snd.e * g.snd.f = 0 := by
  rcases hnilp with ⟨m, hm⟩
  set Δ : ℂ := 4 * (g.snd.h ^ 2 + g.snd.e * g.snd.f)
  by_cases hΔ : Δ = 0
  · dsimp only [Δ] at hΔ
    linear_combination hΔ / 4
  · have hpow : (LieModule.toEnd ℂ SL2x2 SL2x2 g) ^ (2 * m + 1) = 0 := by
      have : 2 * m + 1 = (m + 1) + m := by omega
      rw [this, pow_add, hm, mul_zero]
    have hall : ∀ v : SL2x2, ⁅g.snd, v.snd⁆ = 0 := by
      intro v
      have hv := congrArg (fun f : Module.End ℂ SL2x2 => (f v).snd) hpow
      simp only [LinearMap.zero_apply, SL2x2.zero_snd] at hv
      rw [toEnd_odd_pow_snd] at hv
      rcases smul_eq_zero.mp hv with h0 | h0
      · exact absurd (pow_eq_zero_c h0) hΔ
      · exact h0
    have hE := hall E2
    have hF := hall F2
    have h1 := congrArg SL2.e hE
    have h2 := congrArg SL2.h hE
    have h3 := congrArg SL2.h hF
    simp [E2, F2, SL2.E, SL2.F] at h1 h2 h3
    simp [h1, h2, h3]

lemma nSub_maximal_unipotent : Maximal OMA.S_mo_443843.Unipotent nSub := by
  constructor
  · intro ⟨x, hx1, hx2, hx3, hx4⟩
    refine ⟨3, ?_⟩
    apply LinearMap.ext
    intro v
    change ⁅x, ⁅x, ⁅x, v⁆⁆⁆ = 0
    apply SL2x2.ext <;> apply SL2.ext <;> simp [hx1, hx2, hx3, hx4]
  · intro m hm hnm g hg
    have h1 := sl2_det_zero_of_ad_nilp_fst g (hm ⟨g, hg⟩)
    have h2 := sl2_det_zero_of_ad_nilp_fst (g + E1) (hm ⟨g + E1, m.add_mem hg (hnm E1_mem_nSub)⟩)
    simp [E1, SL2.E] at h2
    have hf1 : g.fst.f = 0 := by linear_combination h2 - h1
    have hh1 : g.fst.h = 0 := by
      have : g.fst.h ^ 2 = 0 := by linear_combination h1 - g.fst.e * hf1
      exact sq_eq_zero_iff.mp this
    have h3 := sl2_det_zero_of_ad_nilp_snd g (hm ⟨g, hg⟩)
    have h4 := sl2_det_zero_of_ad_nilp_snd (g + E2) (hm ⟨g + E2, m.add_mem hg (hnm E2_mem_nSub)⟩)
    simp [E2, SL2.E] at h4
    have hf2 : g.snd.f = 0 := by linear_combination h4 - h3
    have hh2 : g.snd.h = 0 := by
      have : g.snd.h ^ 2 = 0 := by linear_combination h3 - g.snd.e * hf2
      exact sq_eq_zero_iff.mp this
    exact ⟨hh1, hf1, hh2, hf2⟩

/-! ### Finite-dimensional `sl_2(ℂ)` representation theory: `ker E ⊕ range F = M` -/

section SL2Rep

variable {M : Type} [AddCommGroup M] [Module ℂ M]

private lemma nilp_shift_inj (T : Module.End ℂ M) (d : ℕ) (μ : ℂ) (hμ : μ ≠ 0) (x : M)
    (hTd : (T ^ d) x = 0) (hTx : (T + μ • (1 : Module.End ℂ M)) x = 0) : x = 0 := by
  have hT : T x = (-μ) • x := by
    have : T x + μ • x = 0 := by
      simpa [LinearMap.add_apply, LinearMap.smul_apply] using hTx
    exact eq_neg_of_add_eq_zero_left this |>.trans (by simp [neg_smul])
  have hpow : ∀ k : ℕ, (T ^ k) x = (-μ) ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hT, smul_smul, pow_succ]
  have hd := hpow d
  rw [hTd] at hd
  rcases smul_eq_zero.mp hd.symm with h0 | h0
  · exact absurd (neg_eq_zero.mp (pow_eq_zero_c h0)) hμ
  · exact h0

private lemma nilp_shift_pow_inj (T : Module.End ℂ M) (d : ℕ) (μ : ℂ) (hμ : μ ≠ 0) :
    ∀ (m : ℕ) (x : M), (T ^ d) x = 0 → ((T + μ • (1 : Module.End ℂ M)) ^ m) x = 0 → x = 0
  | 0, x, _, h0 => by simpa using h0
  | m + 1, x, hTd, h0 => by
    set S : Module.End ℂ M := T + μ • (1 : Module.End ℂ M)
    have hcomm : Commute T S := by
      dsimp only [S]
      exact (Commute.refl T).add_right ((Commute.one_right T).smul_right μ)
    have hTdS : (T ^ d) (S x) = 0 := by
      have hc := (hcomm.pow_left d)
      calc (T ^ d) (S x) = (T ^ d * S) x := rfl
        _ = (S * T ^ d) x := by rw [hc.eq]
        _ = S ((T ^ d) x) := rfl
        _ = 0 := by rw [hTd, map_zero]
    have hSm : (S ^ m) (S x) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ]
      exact h0
    have hSx : S x = 0 := nilp_shift_pow_inj T d μ hμ m (S x) hTdS hSm
    exact nilp_shift_inj T d μ hμ x hTd hSx

private lemma gen_eigenvector_vanishes [FiniteDimensional ℂ M]
    (H : Module.End ℂ M) (d : ℕ) (c : ℕ → ℂ) (hc : Function.Injective c) (w : ℕ → M)
    (hw : ∀ k, ((H - c k • (1 : Module.End ℂ M)) ^ d) (w k) = 0) :
    ∃ k, w k = 0 := by
  by_contra hall
  push Not at hall
  set n := Module.finrank ℂ M + 1
  have hli : LinearIndependent ℂ (fun i : Fin n => w i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    by_contra haj
    let P : Finset (Fin n) → Polynomial ℂ :=
      fun s => ∏ i ∈ s, (Polynomial.X - Polynomial.C (c i)) ^ d
    have hstep : ∀ (s : Finset (Fin n)), j ∉ s →
        ∀ x : M, ((H - c j • (1 : Module.End ℂ M)) ^ d) x = 0 →
        (Polynomial.aeval H (P s)) x = 0 → x = 0 := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _ x _ hx
        simpa [P] using hx
      | @insert i s hi ih =>
        intro hj x hxj hxP
        have hij : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self i s)
        have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        set y : M := (Polynomial.aeval H (P s)) x
        have hyj : ((H - c j • (1 : Module.End ℂ M)) ^ d) y = 0 := by
          have hc1 : Commute (Polynomial.aeval H ((Polynomial.X - Polynomial.C (c j)) ^ d))
              (Polynomial.aeval H (P s)) := by
            rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
          have hq : Polynomial.aeval H ((Polynomial.X - Polynomial.C (c j)) ^ d) =
              (H - c j • (1 : Module.End ℂ M)) ^ d := by
            simp [Algebra.algebraMap_eq_smul_one]
          rw [← hq] at hxj ⊢
          calc (Polynomial.aeval H ((Polynomial.X - Polynomial.C (c j)) ^ d)) y
              = (Polynomial.aeval H ((Polynomial.X - Polynomial.C (c j)) ^ d) *
                  Polynomial.aeval H (P s)) x := rfl
            _ = (Polynomial.aeval H (P s) *
                  Polynomial.aeval H ((Polynomial.X - Polynomial.C (c j)) ^ d)) x := by rw [hc1.eq]
            _ = (Polynomial.aeval H (P s))
                  ((Polynomial.aeval H ((Polynomial.X - Polynomial.C (c j)) ^ d)) x) := rfl
            _ = 0 := by rw [hxj, map_zero]
        have hyi : (((H - c j • (1 : Module.End ℂ M)) +
            (c j - c i) • (1 : Module.End ℂ M)) ^ d) y = 0 := by
          have heq : (H - c j • (1 : Module.End ℂ M)) + (c j - c i) • (1 : Module.End ℂ M) =
              H - c i • (1 : Module.End ℂ M) := by
            rw [sub_smul]
            abel
          rw [heq]
          have hPins : P (insert i s) = (Polynomial.X - Polynomial.C (c i)) ^ d * P s := by
            simp [P, Finset.prod_insert hi]
          rw [hPins, map_mul, Module.End.mul_apply] at hxP
          simpa [Algebra.algebraMap_eq_smul_one] using hxP
        have hμ : c j - c i ≠ 0 := sub_ne_zero.mpr (fun h => hij (Fin.ext (hc h.symm)))
        have hy0 : y = 0 := nilp_shift_pow_inj _ d (c j - c i) hμ d y hyj hyi
        exact ih hjs x hxj hy0
    have hkill : (Polynomial.aeval H (P (Finset.univ.erase j))) (∑ i : Fin n, a i • w i) = 0 := by
      rw [ha, map_zero]
    rw [map_sum] at hkill
    have hsum : ∑ i : Fin n, (Polynomial.aeval H (P (Finset.univ.erase j))) (a i • w i) =
        a j • (Polynomial.aeval H (P (Finset.univ.erase j))) (w j) := by
      rw [Finset.sum_eq_single j]
      · rw [map_smul]
      · intro i _ hij
        rw [map_smul]
        have himem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hfac : P (Finset.univ.erase j) =
            P ((Finset.univ.erase j).erase i) * (Polynomial.X - Polynomial.C (c i)) ^ d := by
          dsimp only [P]
          exact (Finset.mul_prod_erase (Finset.univ.erase j)
            (fun k => (Polynomial.X - Polynomial.C (c k)) ^ d) himem).symm.trans (mul_comm _ _)
        rw [hfac, map_mul, Module.End.mul_apply]
        have hzi : (Polynomial.aeval H ((Polynomial.X - Polynomial.C (c i)) ^ d)) (w i) = 0 := by
          simpa [Algebra.algebraMap_eq_smul_one] using hw i
        rw [hzi, map_zero, smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum] at hkill
    rcases smul_eq_zero.mp hkill with h0 | h0
    · exact haj h0
    · exact hall j (hstep (Finset.univ.erase j) (by simp) (w j) (hw j) h0)
  have hle : n ≤ Module.finrank ℂ M := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

private lemma fitting_lemma [FiniteDimensional ℂ M] (T : Module.End ℂ M) :
    ∃ d : ℕ, ∀ k ≥ d,
      LinearMap.ker (T ^ k) ⊓ LinearMap.range (T ^ k) = ⊥ ∧
      LinearMap.ker (T ^ k) ⊔ LinearMap.range (T ^ k) = ⊤ := by
  classical
  have h_ex : ∃ n : ℕ, n ∈ Set.range (fun k : ℕ => Module.finrank ℂ (LinearMap.range (T ^ k))) :=
    ⟨_, 0, rfl⟩
  rcases Nat.find_spec h_ex with ⟨d, hd⟩
  refine ⟨d, fun k hk => ?_⟩
  have hrange_anti : ∀ a b : ℕ, a ≤ b → LinearMap.range (T ^ b) ≤ LinearMap.range (T ^ a) := by
    rintro a b hab _ ⟨x, rfl⟩
    refine ⟨(T ^ (b - a)) x, ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hab]
  have hker_mono : ∀ a b : ℕ, a ≤ b → LinearMap.ker (T ^ a) ≤ LinearMap.ker (T ^ b) := by
    intro a b hab x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have : b = (b - a) + a := (Nat.sub_add_cancel hab).symm
    rw [this, pow_add, Module.End.mul_apply, hx, map_zero]
  have hmin : ∀ j, Module.finrank ℂ (LinearMap.range (T ^ d)) ≤
      Module.finrank ℂ (LinearMap.range (T ^ j)) := by
    intro j
    dsimp only at hd
    rw [hd]
    exact Nat.find_min' h_ex ⟨j, rfl⟩
  have hr_eq : Module.finrank ℂ (LinearMap.range (T ^ (2 * k))) =
      Module.finrank ℂ (LinearMap.range (T ^ k)) := by
    apply le_antisymm
    · exact Submodule.finrank_mono (hrange_anti k (2 * k) (by omega))
    · exact le_trans (Submodule.finrank_mono (hrange_anti d k hk)) (hmin (2 * k))
  have hker_eq : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (2 * k)) := by
    apply Submodule.eq_of_le_of_finrank_eq (hker_mono k (2 * k) (by omega))
    have h1 := LinearMap.finrank_range_add_finrank_ker (T ^ k)
    have h2 := LinearMap.finrank_range_add_finrank_ker (T ^ (2 * k))
    omega
  have hinf : LinearMap.ker (T ^ k) ⊓ LinearMap.range (T ^ k) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxker, y, rfl⟩
    change (T ^ k) ((T ^ k) y) = 0 at hxker
    have hy : y ∈ LinearMap.ker (T ^ (2 * k)) := by
      rw [LinearMap.mem_ker, two_mul, pow_add, Module.End.mul_apply]
      exact hxker
    rw [← hker_eq, LinearMap.mem_ker] at hy
    exact hy
  have hsup : LinearMap.ker (T ^ k) ⊔ LinearMap.range (T ^ k) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (T ^ k)) (LinearMap.range (T ^ k))
    rw [hinf, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker (T ^ k)
    omega
  exact ⟨hinf, hsup⟩

private lemma sl2_H_E_shift (E H : Module.End ℂ M) (hHE : H * E - E * H = (2 : ℂ) • E)
    (c : ℂ) (v : M) :
    (H - (c + 2) • (1 : Module.End ℂ M)) (E v) = E ((H - c • (1 : Module.End ℂ M)) v) := by
  have h1 : H (E v) - E (H v) = (2 : ℂ) • E v := by
    simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] using
      congrArg (fun f : Module.End ℂ M => f v) hHE
  have h2 : H (E v) = E (H v) + (2 : ℂ) • E v := by rw [← h1]; abel
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h2]
  module

private lemma sl2_H_E_shift_pow (E H : Module.End ℂ M) (hHE : H * E - E * H = (2 : ℂ) • E)
    (c : ℂ) (d : ℕ) (v : M) :
    ((H - (c + 2) • (1 : Module.End ℂ M)) ^ d) (E v) =
      E (((H - c • (1 : Module.End ℂ M)) ^ d) v) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
      sl2_H_E_shift E H hHE]

private lemma sl2_H_E_pow_shift_pow (E H : Module.End ℂ M) (hHE : H * E - E * H = (2 : ℂ) • E)
    (c : ℂ) (d : ℕ) :
    ∀ (r : ℕ) (v : M), ((H - (c + 2 * (r : ℂ)) • (1 : Module.End ℂ M)) ^ d) ((E ^ r) v) =
      (E ^ r) (((H - c • (1 : Module.End ℂ M)) ^ d) v)
  | 0, v => by simp
  | r + 1, v => by
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have hrew : c + 2 * ((r + 1 : ℕ) : ℂ) = (c + 2 * (r : ℂ)) + 2 := by push_cast; ring
    rw [hrew, sl2_H_E_shift_pow E H hHE, sl2_H_E_pow_shift_pow E H hHE c d r v]

private lemma sl2_H_F_shift (H F : Module.End ℂ M) (hHF : H * F - F * H = (-2 : ℂ) • F)
    (c : ℂ) (v : M) :
    (H - c • (1 : Module.End ℂ M)) (F v) = F ((H - (c + 2) • (1 : Module.End ℂ M)) v) := by
  have h1 : H (F v) - F (H v) = (-2 : ℂ) • F v := by
    simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] using
      congrArg (fun f : Module.End ℂ M => f v) hHF
  have h2 : H (F v) = F (H v) + (-2 : ℂ) • F v := by rw [← h1]; abel
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h2]
  module

private lemma sl2_H_F_shift_pow (H F : Module.End ℂ M) (hHF : H * F - F * H = (-2 : ℂ) • F)
    (c : ℂ) (d : ℕ) (v : M) :
    ((H - c • (1 : Module.End ℂ M)) ^ d) (F v) =
      F (((H - (c + 2) • (1 : Module.End ℂ M)) ^ d) v) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
      sl2_H_F_shift H F hHF]

private lemma sl2_H_F_pow_eig (H F : Module.End ℂ M) (hHF : H * F - F * H = (-2 : ℂ) • F)
    (lam : ℂ) (v : M) (hv : H v = lam • v) :
    ∀ k : ℕ, H ((F ^ k) v) = (lam - 2 * (k : ℂ)) • (F ^ k) v
  | 0 => by simpa using hv
  | k + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h1 : H (F ((F ^ k) v)) - F (H ((F ^ k) v)) = (-2 : ℂ) • F ((F ^ k) v) := by
      simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] using
        congrArg (fun f : Module.End ℂ M => f ((F ^ k) v)) hHF
    have h2 : H (F ((F ^ k) v)) = F (H ((F ^ k) v)) + (-2 : ℂ) • F ((F ^ k) v) := by
      rw [← h1]; abel
    rw [h2, sl2_H_F_pow_eig H F hHF lam v hv k, map_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma sl2_E_F_pow_eig (E H F : Module.End ℂ M)
    (hHF : H * F - F * H = (-2 : ℂ) • F) (hEF : E * F - F * E = H)
    (lam : ℂ) (v : M) (hvH : H v = lam • v) (hvE : E v = 0) :
    ∀ k : ℕ, E ((F ^ (k + 1)) v) = ((k + 1 : ℂ) * (lam - (k : ℂ))) • (F ^ k) v
  | 0 => by
    have h1 : E (F v) - F (E v) = H v := by
      simpa [LinearMap.sub_apply, Module.End.mul_apply] using
        congrArg (fun f : Module.End ℂ M => f v) hEF
    have h2 : E (F v) = F (E v) + H v := by rw [← h1]; abel
    rw [pow_one, pow_zero, Module.End.one_apply, h2, hvE, map_zero, zero_add, hvH]
    congr 1
    ring
  | k + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    have h1 : E (F ((F ^ (k + 1)) v)) - F (E ((F ^ (k + 1)) v)) = H ((F ^ (k + 1)) v) := by
      simpa [LinearMap.sub_apply, Module.End.mul_apply] using
        congrArg (fun f : Module.End ℂ M => f ((F ^ (k + 1)) v)) hEF
    have h2 : E (F ((F ^ (k + 1)) v)) = F (E ((F ^ (k + 1)) v)) + H ((F ^ (k + 1)) v) := by
      rw [← h1]; abel
    rw [h2, sl2_E_F_pow_eig E H F hHF hEF lam v hvH hvE k, map_smul,
      sl2_H_F_pow_eig H F hHF lam v hvH (k + 1)]
    have hF : F ((F ^ k) v) = (F ^ (k + 1)) v := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hF, ← add_smul]
    congr 1
    push_cast
    ring

private lemma sl2_E_pow_F_comm (E H F : Module.End ℂ M)
    (hHE : H * E - E * H = (2 : ℂ) • E) (hEF : E * F - F * E = H) :
    ∀ (k : ℕ) (u : M),
      (E ^ (k + 1)) (F u) - F ((E ^ (k + 1)) u) =
        ((k + 1 : ℂ)) • ((H - (k : ℂ) • (1 : Module.End ℂ M)) ((E ^ k) u))
  | 0, u => by
    have h1 : E (F u) - F (E u) = H u := by
      simpa [LinearMap.sub_apply, Module.End.mul_apply] using
        congrArg (fun f : Module.End ℂ M => f u) hEF
    simpa using h1
  | k + 1, u => by
    have h1 : E (F ((E ^ (k + 1)) u)) - F (E ((E ^ (k + 1)) u)) = H ((E ^ (k + 1)) u) := by
      simpa [LinearMap.sub_apply, Module.End.mul_apply] using
        congrArg (fun f : Module.End ℂ M => f ((E ^ (k + 1)) u)) hEF
    have ih := sl2_E_pow_F_comm E H F hHE hEF k u
    have hpow : (E ^ (k + 2)) (F u) - F ((E ^ (k + 2)) u) =
        E ((E ^ (k + 1)) (F u) - F ((E ^ (k + 1)) u)) +
        (E (F ((E ^ (k + 1)) u)) - F (E ((E ^ (k + 1)) u))) := by
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, map_sub]
      abel
    rw [hpow, ih, h1, map_smul, ← sl2_H_E_shift E H hHE]
    have hE : E ((E ^ k) u) = (E ^ (k + 1)) u := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hE]
    set z : M := (E ^ (k + 1)) u
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, smul_sub,
      smul_smul]
    push_cast
    module

private lemma sl2_ker_E_inf_range_F_eq_bot [FiniteDimensional ℂ M]
    (E H F : Module.End ℂ M)
    (hHE : H * E - E * H = (2 : ℂ) • E)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H) :
    LinearMap.ker E ⊓ LinearMap.range F = ⊥ := by
  set W : Submodule ℂ M := LinearMap.ker E ⊓ LinearMap.range F
  by_contra hWne
  have hNontriv : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  have hH_inv : ∀ x ∈ W, H x ∈ W := by
    rintro x ⟨hxE, u, rfl⟩
    refine ⟨?_, ?_⟩
    · change E (F u) = 0 at hxE
      change E (H (F u)) = 0
      have h1 : H (E (F u)) - E (H (F u)) = (2 : ℂ) • E (F u) := by
        simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] using
          congrArg (fun f : Module.End ℂ M => f (F u)) hHE
      rw [hxE, map_zero, smul_zero, zero_sub, neg_eq_zero] at h1
      exact h1
    · refine ⟨H u - (2 : ℂ) • u, ?_⟩
      have h1 : H (F u) - F (H u) = (-2 : ℂ) • F u := by
        simpa [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] using
          congrArg (fun f : Module.End ℂ M => f u) hHF
      have h2 : H (F u) = F (H u) + (-2 : ℂ) • F u := by rw [← h1]; abel
      rw [map_sub, map_smul, h2, neg_smul]
      abel
  let H_W : Module.End ℂ W := H.restrict hH_inv
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue H_W
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hlam.exists_hasEigenvector
  let v : M := v₀.1
  have hv_ne : v ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  have hvE : E v = 0 := v₀.2.1
  obtain ⟨u, hu⟩ := v₀.2.2
  change F u = v at hu
  have hvH : H v = lam • v := by
    have h1 := hv₀_mem
    rw [Module.End.mem_eigenspace_iff] at h1
    exact congrArg Subtype.val h1
  -- Show `lam` is a nonnegative integer `n`
  have hF_vanish : ∃ m : ℕ, (F ^ m) v = 0 := by
    apply gen_eigenvector_vanishes H 1 (fun k => lam - 2 * (k : ℂ))
    · intro a b hab
      have : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by linear_combination -hab
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this)
    · intro k
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sl2_H_F_pow_eig H F hHF lam v hvH k, sub_self]
  classical
  let m := Nat.find hF_vanish
  have hm0 : (F ^ m) v = 0 := Nat.find_spec hF_vanish
  have hm_pos : 0 < m := by
    by_contra h0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero, Module.End.one_apply] at hm0
    exact hv_ne hm0
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
  rw [hn] at hm0
  have hFn_ne : (F ^ n) v ≠ 0 := Nat.find_min hF_vanish (by omega)
  have hlam_eq : lam = (n : ℂ) := by
    have hE0 : E ((F ^ (n + 1)) v) = 0 := by rw [hm0, map_zero]
    rw [sl2_E_F_pow_eig E H F hHF hEF lam v hvH hvE n] at hE0
    rcases smul_eq_zero.mp hE0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exfalso
        have : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h1
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) this
      · exact sub_eq_zero.mp h1
    · exact absurd h0 hFn_ne
  -- Fitting decomposition for `S = H - lam • 1` and `T = H - (lam + 2) • 1`
  set S : Module.End ℂ M := H - lam • (1 : Module.End ℂ M)
  set T : Module.End ℂ M := H - (lam + 2) • (1 : Module.End ℂ M)
  obtain ⟨d₁, hd₁⟩ := fitting_lemma S
  obtain ⟨d₂, hd₂⟩ := fitting_lemma T
  set d := max d₁ d₂ + 1
  have hS_fit := hd₁ d (by omega)
  have hT_fit := hd₂ d (by omega)
  have hu_mem : u ∈ LinearMap.ker (T ^ d) ⊔ LinearMap.range (T ^ d) := by
    rw [hT_fit.2]; trivial
  rcases Submodule.mem_sup.mp hu_mem with ⟨u₁, hu₁, u₂, ⟨w, rfl⟩, hu_eq⟩
  have hFu₂_range : F ((T ^ d) w) ∈ LinearMap.range (S ^ d) :=
    ⟨F w, sl2_H_F_shift_pow H F hHF lam d w⟩
  have hFu₁_ker : F u₁ ∈ LinearMap.ker (S ^ d) := by
    rw [LinearMap.mem_ker] at hu₁ ⊢
    rw [sl2_H_F_shift_pow H F hHF lam d u₁, hu₁, map_zero]
  have hv_ker : v ∈ LinearMap.ker (S ^ d) := by
    rw [LinearMap.mem_ker]
    have hSv : S v = 0 := by
      simp [S, hvH]
    have hdpos : d = (d - 1) + 1 := by omega
    rw [hdpos, pow_succ, Module.End.mul_apply, hSv, map_zero]
  have hFu₂_zero : F ((T ^ d) w) = 0 := by
    have hmem : F ((T ^ d) w) ∈ LinearMap.ker (S ^ d) ⊓ LinearMap.range (S ^ d) := by
      refine ⟨?_, hFu₂_range⟩
      have heq : F ((T ^ d) w) = v - F u₁ := by
        rw [← hu, ← hu_eq, map_add]
        abel
      rw [heq]
      exact Submodule.sub_mem _ hv_ker hFu₁_ker
    rw [hS_fit.1] at hmem
    exact hmem
  have hFu₁ : F u₁ = v := by
    rw [← hu, ← hu_eq, map_add, hFu₂_zero, add_zero]
  -- Now show `(E ^ k) u₁ = 0` for large `k`, and descend to `k = 0`
  have hE_vanish : ∃ K : ℕ, (E ^ K) u₁ = 0 := by
    apply gen_eigenvector_vanishes H d (fun k => (lam + 2) + 2 * (k : ℂ))
    · intro a b hab
      have : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by linear_combination hab
      exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this)
    · intro k
      rw [sl2_H_E_pow_shift_pow E H hHE (lam + 2) d k u₁]
      rw [LinearMap.mem_ker] at hu₁
      rw [hu₁, map_zero]
  obtain ⟨K, hK⟩ := hE_vanish
  have hdesc : ∀ j : ℕ, j ≤ K → (E ^ (K - j)) u₁ = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hK
    | succ j ih =>
      intro hj
      set k := K - (j + 1)
      have hk1 : K - j = k + 1 := by omega
      have hEk1 : (E ^ (k + 1)) u₁ = 0 := by
        rw [← hk1]
        exact ih (by omega)
      have hEF0 : (E ^ (k + 1)) (F u₁) = 0 := by
        rw [hFu₁, pow_succ, Module.End.mul_apply, hvE, map_zero]
      have hcomm := sl2_E_pow_F_comm E H F hHE hEF k u₁
      rw [hEF0, hEk1, map_zero, sub_self] at hcomm
      have hHk : (H - (k : ℂ) • (1 : Module.End ℂ M)) ((E ^ k) u₁) = 0 := by
        rcases smul_eq_zero.mp hcomm.symm with h0 | h0
        · exfalso
          have : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h0
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) this
        · exact h0
      have hTd : ((H - ((lam + 2) + 2 * (k : ℂ)) • (1 : Module.End ℂ M)) ^ d) ((E ^ k) u₁) = 0 := by
        rw [sl2_H_E_pow_shift_pow E H hHE (lam + 2) d k u₁]
        rw [LinearMap.mem_ker] at hu₁
        rw [hu₁, map_zero]
      have hshift : ((H - ((lam + 2) + 2 * (k : ℂ)) • (1 : Module.End ℂ M)) +
          (lam + (k : ℂ) + 2) • (1 : Module.End ℂ M)) ((E ^ k) u₁) = 0 := by
        convert hHk using 2
        ext x
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply]
        module
      have hμ : lam + (k : ℂ) + 2 ≠ 0 := by
        rw [hlam_eq]
        have : ((n + k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        convert this using 1
        push_cast
        ring
      exact nilp_shift_inj _ d (lam + (k : ℂ) + 2) hμ ((E ^ k) u₁) hTd hshift
  have hu₁_zero : u₁ = 0 := by
    have h0 := hdesc K (le_refl K)
    simpa using h0
  rw [hu₁_zero, map_zero] at hFu₁
  exact hv_ne hFu₁.symm

private lemma sl2_ker_E_sup_range_F_eq_top [FiniteDimensional ℂ M]
    (E H F : Module.End ℂ M)
    (hHE : H * E - E * H = (2 : ℂ) • E)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H) :
    LinearMap.ker E ⊔ LinearMap.range F = ⊤ := by
  have h1 := sl2_ker_E_inf_range_F_eq_bot E H F hHE hHF hEF
  have hHE' : (-H) * F - F * (-H) = (2 : ℂ) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, hHF, ← neg_smul]
    norm_num
  have hHF' : (-H) * E - E * (-H) = (-2 : ℂ) • E := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub, hHE, ← neg_smul]
  have hEF' : F * E - E * F = -H := by rw [← neg_sub, hEF]
  have h2 := sl2_ker_E_inf_range_F_eq_bot F (-H) E hHE' hHF' hEF'
  have hr1 : Module.finrank ℂ (LinearMap.ker E) + Module.finrank ℂ (LinearMap.range F) ≤
      Module.finrank ℂ M := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker E) (LinearMap.range F)
    rw [h1, finrank_bot, add_zero] at h
    rw [← h]
    exact Submodule.finrank_le _
  have hr2 : Module.finrank ℂ (LinearMap.ker F) + Module.finrank ℂ (LinearMap.range E) ≤
      Module.finrank ℂ M := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker F) (LinearMap.range E)
    rw [h2, finrank_bot, add_zero] at h
    rw [← h]
    exact Submodule.finrank_le _
  have hrnE := LinearMap.finrank_range_add_finrank_ker E
  have hrnF := LinearMap.finrank_range_add_finrank_ker F
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker E) (LinearMap.range F)
  rw [h1, finrank_bot, add_zero] at h
  omega

lemma sl2_ker_E1_E2 [FiniteDimensional ℂ M]
    (E H F E₂ : Module.End ℂ M)
    (hHE : H * E - E * H = (2 : ℂ) • E)
    (hHF : H * F - F * H = (-2 : ℂ) • F)
    (hEF : E * F - F * E = H)
    (hE₂E : E₂ * E = E * E₂)
    (hE₂F : E₂ * F = F * E₂)
    (v : M) (hv : E (E₂ v) = 0) :
    ∃ a b : M, v = a + b ∧ E a = 0 ∧ E₂ b = 0 := by
  have hsup := sl2_ker_E_sup_range_F_eq_top E H F hHE hHF hEF
  have hinf := sl2_ker_E_inf_range_F_eq_bot E H F hHE hHF hEF
  have hv_mem : v ∈ LinearMap.ker E ⊔ LinearMap.range F := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hv_mem with ⟨a, ha, b, ⟨u, rfl⟩, rfl⟩
  rw [LinearMap.mem_ker] at ha
  have h1 : E (F (E₂ u)) = 0 := by
    have hEa : E (E₂ a) = 0 := by
      calc E (E₂ a) = (E * E₂) a := rfl
        _ = (E₂ * E) a := by rw [hE₂E]
        _ = E₂ (E a) := rfl
        _ = 0 := by rw [ha, map_zero]
    have hFu : E₂ (F u) = F (E₂ u) := congrArg (fun f : Module.End ℂ M => f u) hE₂F
    rw [map_add, map_add, hEa, zero_add, hFu] at hv
    exact hv
  have h2 : F (E₂ u) ∈ LinearMap.ker E ⊓ LinearMap.range F := ⟨h1, E₂ u, rfl⟩
  rw [hinf] at h2
  have h3 : E₂ (F u) = 0 := by
    have hFu : E₂ (F u) = F (E₂ u) := congrArg (fun f : Module.End ℂ M => f u) hE₂F
    rw [hFu]
    exact h2
  exact ⟨a, F u, rfl, ha, h3⟩

end SL2Rep

/-! ### The 3-dimensional nilpotent `nSub`-module `N = ℂ[x, y] / (x, y)^2` -/

abbrev NMod := Fin 3 → ℂ

def rhoLin (x : nSub) : Module.End ℂ NMod where
  toFun v := ![0, x.1.fst.e * v 0, x.1.snd.e * v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

local instance instLieRingEndNMod : LieRing (Module.End ℂ NMod) := LieRing.ofAssociativeRing
local instance instLieAlgEndNMod : LieAlgebra ℂ (Module.End ℂ NMod) := LieAlgebra.ofAssociativeAlgebra

def rho : nSub →ₗ⁅ℂ⁆ Module.End ℂ NMod where
  toFun := rhoLin
  map_add' x y := by
    ext v i
    fin_cases i <;> simp [rhoLin, add_mul]
  map_smul' c x := by
    ext v i
    fin_cases i <;> simp [rhoLin, mul_assoc]
  map_lie' {x y} := by
    ext v i
    have hlie : ⁅x, y⁆ = 0 := by
      apply Subtype.ext
      change ⁅x.1, y.1⁆ = 0
      rcases x.2 with ⟨hx1, hx2, hx3, hx4⟩
      rcases y.2 with ⟨hy1, hy2, hy3, hy4⟩
      apply SL2x2.ext <;> apply SL2.ext <;> simp [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]
    rw [hlie]
    fin_cases i <;> simp [rhoLin, Ring.lie_def]

lemma rho_nilp (x : nSub) : IsNilpotent (rho x) := by
  refine ⟨2, ?_⟩
  ext v i
  fin_cases i <;> simp [pow_two, rho, rhoLin]

end MO443843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro hmain
  open MO443843 in
  obtain ⟨M, _, _, _, σ, j, p, hpj, hcomm⟩ :=
    hmain SL2x2 sl2x2_radical_eq_bot nSub nSub_maximal_unipotent NMod rho rho_nilp
  let : LieRing (Module.End ℂ M) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (Module.End ℂ M) := LieAlgebra.ofAssociativeAlgebra
  let e1 : nSub := ⟨E1, E1_mem_nSub⟩
  let e2 : nSub := ⟨E2, E2_mem_nSub⟩
  have hHE : σ H1 * σ E1 - σ E1 * σ H1 = (2 : ℂ) • σ E1 := by
    calc σ H1 * σ E1 - σ E1 * σ H1 = ⁅σ H1, σ E1⁆ := rfl
      _ = σ ⁅H1, E1⁆ := (σ.map_lie H1 E1).symm
      _ = σ ((2 : ℂ) • E1) := by congr 1; apply SL2x2.ext <;> apply SL2.ext <;> simp [H1, E1, SL2.H, SL2.E]
      _ = (2 : ℂ) • σ E1 := map_smul σ (2 : ℂ) E1
  have hHF : σ H1 * σ F1 - σ F1 * σ H1 = (-2 : ℂ) • σ F1 := by
    calc σ H1 * σ F1 - σ F1 * σ H1 = ⁅σ H1, σ F1⁆ := rfl
      _ = σ ⁅H1, F1⁆ := (σ.map_lie H1 F1).symm
      _ = σ ((-2 : ℂ) • F1) := by congr 1; apply SL2x2.ext <;> apply SL2.ext <;> simp [H1, F1, SL2.H, SL2.F]
      _ = (-2 : ℂ) • σ F1 := map_smul σ (-2 : ℂ) F1
  have hEF : σ E1 * σ F1 - σ F1 * σ E1 = σ H1 := by
    calc σ E1 * σ F1 - σ F1 * σ E1 = ⁅σ E1, σ F1⁆ := rfl
      _ = σ ⁅E1, F1⁆ := (σ.map_lie E1 F1).symm
      _ = σ H1 := by congr 1; apply SL2x2.ext <;> apply SL2.ext <;> simp [E1, F1, H1, SL2.E, SL2.F, SL2.H]
  have hE2E : σ E2 * σ E1 = σ E1 * σ E2 := by
    apply sub_eq_zero.mp
    calc σ E2 * σ E1 - σ E1 * σ E2 = ⁅σ E2, σ E1⁆ := rfl
      _ = σ ⁅E2, E1⁆ := (σ.map_lie E2 E1).symm
      _ = σ 0 := by congr 1; apply SL2x2.ext <;> apply SL2.ext <;> simp [E1, E2, SL2.E]
      _ = 0 := map_zero σ
  have hE2F : σ E2 * σ F1 = σ F1 * σ E2 := by
    apply sub_eq_zero.mp
    calc σ E2 * σ F1 - σ F1 * σ E2 = ⁅σ E2, σ F1⁆ := rfl
      _ = σ ⁅E2, F1⁆ := (σ.map_lie E2 F1).symm
      _ = σ 0 := by congr 1; apply SL2x2.ext <;> apply SL2.ext <;> simp [F1, E2, SL2.F, SL2.E]
      _ = 0 := map_zero σ
  let v0 : NMod := ![1, 0, 0]
  let m0 : M := j v0
  have hm0 : (σ E1) ((σ E2) m0) = 0 := by
    have hc1 := congrArg (fun f : NMod →ₗ[ℂ] M => f (rho e2 v0)) (hcomm e1).1
    have hc2 := congrArg (fun f : NMod →ₗ[ℂ] M => f v0) (hcomm e2).1
    simp only [LinearMap.comp_apply] at hc1 hc2
    rw [show m0 = j v0 from rfl, hc2, hc1]
    have hr0 : rho e1 (rho e2 v0) = 0 := by
      ext i
      fin_cases i <;> simp [rho, rhoLin, e1, e2, E1, E2, SL2.E, v0]
    rw [hr0, map_zero]
  obtain ⟨a, b, hab, ha, hb⟩ :=
    MO443843.sl2_ker_E1_E2 (σ E1) (σ H1) (σ F1) (σ E2) hHE hHF hEF hE2E hE2F m0 hm0
  have hpa0 : (p a) 0 = 0 := by
    have hc := congrArg (fun f : M →ₗ[ℂ] NMod => (f a) 1) (hcomm e1).2
    simp only [LinearMap.comp_apply, e1, ha, map_zero, Pi.zero_apply] at hc
    simpa [rho, rhoLin, E1, SL2.E] using hc.symm
  have hpb0 : (p b) 0 = 0 := by
    have hc := congrArg (fun f : M →ₗ[ℂ] NMod => (f b) 2) (hcomm e2).2
    simp only [LinearMap.comp_apply, e2, hb, map_zero, Pi.zero_apply] at hc
    simpa [rho, rhoLin, E2, SL2.E] using hc.symm
  have h1 : (p m0) 0 = 1 := by
    have hc := congrArg (fun f : NMod →ₗ[ℂ] NMod => (f v0) 0) hpj
    simpa [m0, v0] using hc
  rw [hab, map_add, Pi.add_apply, hpa0, hpb0, add_zero] at h1
  norm_num at h1
