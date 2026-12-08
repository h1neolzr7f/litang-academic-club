import OMAStatements.S_mo_433260

-- Problem: Baer involutions fixing the same plane
-- Upstream: formal-conjectures statements/mo-433260.lean:0 (declaration OMA.S_mo_433260.main)
-- Credit: @h1neolzr7f

namespace OMA_mo_433260

open Configuration

/-- Minimal finite right quasifield axioms sufficient to build a projective plane. -/
structure QuasiField (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q] where
  one : Q
  mul : Q → Q → Q
  ldiv : Q → Q → Q
  one_ne_zero : one ≠ 0
  right_distrib : ∀ x y z : Q, mul (x + y) z = mul x z + mul y z
  mul_ldiv : ∀ a b : Q, a ≠ 0 → mul a (ldiv a b) = b
  ldiv_mul : ∀ a b : Q, a ≠ 0 → ldiv a (mul a b) = b

section Plane

variable {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (qf : QuasiField Q)

lemma zero_mul (z : Q) : qf.mul 0 z = 0 := by
  have h := qf.right_distrib 0 0 z
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma neg_mul (x z : Q) : qf.mul (-x) z = -qf.mul x z := by
  have h := qf.right_distrib (-x) x z
  rw [neg_add_cancel, zero_mul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma sub_mul (x y z : Q) : qf.mul (x - y) z = qf.mul x z - qf.mul y z := by
  rw [sub_eq_add_neg, qf.right_distrib, neg_mul, sub_eq_add_neg]

lemma mul_left_cancel {a b c : Q} (ha : a ≠ 0) (h : qf.mul a b = qf.mul a c) : b = c := by
  have h' := congrArg (qf.ldiv a) h
  rwa [qf.ldiv_mul a b ha, qf.ldiv_mul a c ha] at h'

/-- Points and lines of the projective plane over `Q`:
    `inl (x, y)` = affine point `(x, y)` / non-vertical line `y = x*m + k`,
    `inr (inl m)` = slope point at infinity `(m)` / vertical line `x = c`,
    `inr (inr ())` = vertical point at infinity `∞` / line at infinity `ℓ_∞`. -/
abbrev Pt (Q : Type) := (Q × Q) ⊕ Q ⊕ Unit

def inc (l p : Pt Q) : Bool :=
  match l, p with
  | Sum.inl (m, k), Sum.inl (x, y) => decide (y = qf.mul x m + k)
  | Sum.inl (m, _), Sum.inr (Sum.inl m') => decide (m' = m)
  | Sum.inl _, Sum.inr (Sum.inr ()) => false
  | Sum.inr (Sum.inl c), Sum.inl (x, _) => decide (x = c)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => true
  | Sum.inr (Sum.inr ()), Sum.inl _ => false
  | Sum.inr (Sum.inr ()), Sum.inr _ => true

private def mkLineFun (p₁ p₂ : Pt Q) : Pt Q :=
  match p₁, p₂ with
  | Sum.inl (x₁, y₁), Sum.inl (x₂, y₂) =>
      if x₁ = x₂ then Sum.inr (Sum.inl x₁)
      else
        let m := qf.ldiv (x₁ - x₂) (y₁ - y₂)
        Sum.inl (m, y₁ - qf.mul x₁ m)
  | Sum.inl (x, y), Sum.inr (Sum.inl m) => Sum.inl (m, y - qf.mul x m)
  | Sum.inr (Sum.inl m), Sum.inl (x, y) => Sum.inl (m, y - qf.mul x m)
  | Sum.inl (x, _), Sum.inr (Sum.inr ()) => Sum.inr (Sum.inl x)
  | Sum.inr (Sum.inr ()), Sum.inl (x, _) => Sum.inr (Sum.inl x)
  | Sum.inr _, Sum.inr _ => Sum.inr (Sum.inr ())

private lemma eq_or_eq_aux {p₁ p₂ l₁ l₂ : Pt Q}
    (h11 : inc qf l₁ p₁ = true) (h21 : inc qf l₁ p₂ = true)
    (h12 : inc qf l₂ p₁ = true) (h22 : inc qf l₂ p₂ = true) :
    p₁ = p₂ ∨ l₁ = l₂ := by
  by_contra h
  push Not at h
  rcases h with ⟨hp, hl⟩
  cases l₁ with
  | inl mk₁ =>
    rcases mk₁ with ⟨m₁, k₁⟩
    cases l₂ with
    | inl mk₂ =>
      rcases mk₂ with ⟨m₂, k₂⟩
      cases p₁ with
      | inl xy₁ =>
        rcases xy₁ with ⟨x₁, y₁⟩
        cases p₂ with
        | inl xy₂ =>
          rcases xy₂ with ⟨x₂, y₂⟩
          simp only [inc, decide_eq_true_eq] at h11 h21 h12 h22
          by_cases hx : x₁ = x₂
          · subst hx
            exact hp (by simp [h11, h21])
          · have hsub1 : y₁ - y₂ = qf.mul (x₁ - x₂) m₁ := by
              rw [h11, h21, sub_mul]; abel
            have hsub2 : y₁ - y₂ = qf.mul (x₁ - x₂) m₂ := by
              rw [h12, h22, sub_mul]; abel
            have hm : m₁ = m₂ :=
              mul_left_cancel qf (sub_ne_zero.mpr hx) (hsub1.symm.trans hsub2)
            subst hm
            have hk : k₁ = k₂ := add_left_cancel (h11.symm.trans h12)
            exact hl (by simp [hk])
        | inr q₂ =>
          cases q₂ with
          | inl m =>
            simp only [inc, decide_eq_true_eq] at h11 h21 h12 h22
            have hm : m₁ = m₂ := h21.symm.trans h22
            subst hm
            have hk : k₁ = k₂ := add_left_cancel (h11.symm.trans h12)
            exact hl (by simp [hk])
          | inr u => cases u; simp [inc] at h21
      | inr q₁ =>
        cases q₁ with
        | inl m =>
          cases p₂ with
          | inl xy₂ =>
            rcases xy₂ with ⟨x₂, y₂⟩
            simp only [inc, decide_eq_true_eq] at h11 h21 h12 h22
            have hm : m₁ = m₂ := h11.symm.trans h12
            subst hm
            have hk : k₁ = k₂ := add_left_cancel (h21.symm.trans h22)
            exact hl (by simp [hk])
          | inr q₂ =>
            cases q₂ with
            | inl m' =>
              simp only [inc, decide_eq_true_eq] at h11 h21
              exact hp (by simp [h11, h21])
            | inr u => cases u; simp [inc] at h21
        | inr u => cases u; simp [inc] at h11
    | inr r₂ =>
      cases r₂ with
      | inl c₂ =>
        cases p₁ with
        | inl xy₁ =>
          rcases xy₁ with ⟨x₁, y₁⟩
          cases p₂ with
          | inl xy₂ =>
            rcases xy₂ with ⟨x₂, y₂⟩
            simp only [inc, decide_eq_true_eq] at h11 h21 h12 h22
            subst h12; subst h22
            exact hp (by simp [h11, h21])
          | inr q₂ =>
            cases q₂ with
            | inl m => simp [inc] at h22
            | inr u => cases u; simp [inc] at h21
        | inr q₁ =>
          cases q₁ with
          | inl m => simp [inc] at h12
          | inr u => cases u; simp [inc] at h11
      | inr u =>
        cases u
        cases p₁ with
        | inl xy₁ => simp [inc] at h12
        | inr q₁ =>
          cases q₁ with
          | inl m =>
            cases p₂ with
            | inl xy₂ => simp [inc] at h22
            | inr q₂ =>
              cases q₂ with
              | inl m' =>
                simp only [inc, decide_eq_true_eq] at h11 h21
                exact hp (by simp [h11, h21])
              | inr u => cases u; simp [inc] at h21
          | inr u => cases u; simp [inc] at h11
  | inr r₁ =>
    cases r₁ with
    | inl c₁ =>
      cases l₂ with
      | inl mk₂ =>
        rcases mk₂ with ⟨m₂, k₂⟩
        cases p₁ with
        | inl xy₁ =>
          rcases xy₁ with ⟨x₁, y₁⟩
          cases p₂ with
          | inl xy₂ =>
            rcases xy₂ with ⟨x₂, y₂⟩
            simp only [inc, decide_eq_true_eq] at h11 h21 h12 h22
            subst h11; subst h21
            exact hp (by simp [h12, h22])
          | inr q₂ =>
            cases q₂ with
            | inl m => simp [inc] at h21
            | inr u => cases u; simp [inc] at h22
        | inr q₁ =>
          cases q₁ with
          | inl m => simp [inc] at h11
          | inr u => cases u; simp [inc] at h12
      | inr r₂ =>
        cases r₂ with
        | inl c₂ =>
          cases p₁ with
          | inl xy₁ =>
            simp only [inc, decide_eq_true_eq] at h11 h12
            exact hl (by simp [h11.symm.trans h12])
          | inr q₁ =>
            cases q₁ with
            | inl m => simp [inc] at h11
            | inr u₁ =>
              cases u₁
              cases p₂ with
              | inl xy₂ =>
                simp only [inc, decide_eq_true_eq] at h21 h22
                exact hl (by simp [h21.symm.trans h22])
              | inr q₂ =>
                cases q₂ with
                | inl m => simp [inc] at h21
                | inr u₂ => cases u₂; exact hp rfl
        | inr u =>
          cases u
          cases p₁ with
          | inl xy₁ => simp [inc] at h12
          | inr q₁ =>
            cases q₁ with
            | inl m => simp [inc] at h11
            | inr u₁ =>
              cases u₁
              cases p₂ with
              | inl xy₂ => simp [inc] at h22
              | inr q₂ =>
                cases q₂ with
                | inl m => simp [inc] at h21
                | inr u₂ => cases u₂; exact hp rfl
    | inr u₁ =>
      cases u₁
      cases l₂ with
      | inl mk₂ =>
        rcases mk₂ with ⟨m₂, k₂⟩
        cases p₁ with
        | inl xy₁ => simp [inc] at h11
        | inr q₁ =>
          cases q₁ with
          | inl m =>
            cases p₂ with
            | inl xy₂ => simp [inc] at h21
            | inr q₂ =>
              cases q₂ with
              | inl m' =>
                simp only [inc, decide_eq_true_eq] at h12 h22
                exact hp (by simp [h12, h22])
              | inr u => cases u; simp [inc] at h22
          | inr u => cases u; simp [inc] at h12
      | inr r₂ =>
        cases r₂ with
        | inl c₂ =>
          cases p₁ with
          | inl xy₁ => simp [inc] at h11
          | inr q₁ =>
            cases q₁ with
            | inl m => simp [inc] at h12
            | inr u₁ =>
              cases u₁
              cases p₂ with
              | inl xy₂ => simp [inc] at h21
              | inr q₂ =>
                cases q₂ with
                | inl m => simp [inc] at h22
                | inr u₂ => cases u₂; exact hp rfl
        | inr u₂ => cases u₂; exact hl rfl

private def mkHasLines :
    letI : Membership (Pt Q) (Pt Q) := ⟨fun l p => inc qf l p = true⟩
    HasLines (Pt Q) (Pt Q) :=
  letI : Membership (Pt Q) (Pt Q) := ⟨fun l p => inc qf l p = true⟩
  { exists_point := fun l => by
      cases l with
      | inl mk => exact ⟨Sum.inr (Sum.inr ()), by simp [Membership.mem, inc]⟩
      | inr r =>
        cases r with
        | inl c => exact ⟨Sum.inr (Sum.inl 0), by simp [Membership.mem, inc]⟩
        | inr u => cases u; exact ⟨Sum.inl (0, 0), by simp [Membership.mem, inc]⟩
    exists_line := fun p => by
      cases p with
      | inl xy => exact ⟨Sum.inr (Sum.inr ()), by simp [Membership.mem, inc]⟩
      | inr q =>
        cases q with
        | inl m => exact ⟨Sum.inr (Sum.inl 0), by simp [Membership.mem, inc]⟩
        | inr u => cases u; exact ⟨Sum.inl (0, 0), by simp [Membership.mem, inc]⟩
    eq_or_eq := fun h11 h21 h12 h22 => eq_or_eq_aux qf h11 h21 h12 h22
    mkLine := fun {p₁ p₂} _ => mkLineFun qf p₁ p₂
    mkLine_ax := fun {p₁ p₂} _ => by
      cases p₁ with
      | inl xy₁ =>
        rcases xy₁ with ⟨x₁, y₁⟩
        cases p₂ with
        | inl xy₂ =>
          rcases xy₂ with ⟨x₂, y₂⟩
          by_cases hx : x₁ = x₂
          · subst hx
            simp [Membership.mem, mkLineFun, inc]
          · have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
            set m := qf.ldiv (x₁ - x₂) (y₁ - y₂)
            have hm : qf.mul (x₁ - x₂) m = y₁ - y₂ := qf.mul_ldiv _ _ hne
            rw [sub_mul] at hm
            simp only [Membership.mem, mkLineFun, hx, ↓reduceIte, inc, decide_eq_true_eq]
            constructor
            · abel
            · have h2 : qf.mul x₂ m + (y₁ - qf.mul x₁ m) = y₁ - (qf.mul x₁ m - qf.mul x₂ m) := by abel
              rw [h2, hm]
              abel
        | inr q₂ =>
          cases q₂ with
          | inl m =>
            simp only [Membership.mem, mkLineFun, inc, decide_eq_true_eq]
            exact ⟨by abel, trivial⟩
          | inr u => cases u; simp [Membership.mem, mkLineFun, inc]
      | inr q₁ =>
        cases q₁ with
        | inl m =>
          cases p₂ with
          | inl xy₂ =>
            rcases xy₂ with ⟨x₂, y₂⟩
            simp only [Membership.mem, mkLineFun, inc, decide_eq_true_eq]
            exact ⟨trivial, by abel⟩
          | inr q₂ =>
            cases q₂ <;> simp [Membership.mem, mkLineFun, inc]
        | inr u =>
          cases u
          cases p₂ with
          | inl xy₂ => simp [Membership.mem, mkLineFun, inc]
          | inr q₂ =>
            cases q₂ <;> simp [Membership.mem, mkLineFun, inc] }

noncomputable def mkProjectivePlane :
    letI : Membership (Pt Q) (Pt Q) := ⟨fun l p => inc qf l p = true⟩
    ProjectivePlane (Pt Q) (Pt Q) :=
  letI : Membership (Pt Q) (Pt Q) := ⟨fun l p => inc qf l p = true⟩
  letI : HasLines (Pt Q) (Pt Q) := mkHasLines qf
  letI : HasPoints (Pt Q) (Pt Q) := HasLines.hasPoints rfl
  { exists_config := by
      refine ⟨Sum.inr (Sum.inl qf.one), Sum.inl (0, 0), Sum.inl (0, qf.one),
        Sum.inr (Sum.inr ()), Sum.inr (Sum.inl 0), Sum.inl (0, 0), ?_⟩
      simp [Membership.mem, inc, zero_mul, qf.one_ne_zero] }

end Plane

noncomputable def planeOfEquiv {P : Type} {n : ℕ} (incP : P → P → Bool) (e : P ≃ Fin n)
    (h : @ProjectivePlane P P ⟨fun l p => incP l p = true⟩) :
    @ProjectivePlane (Fin n) (Fin n) ⟨fun l p => incP (e.symm l) (e.symm p) = true⟩ :=
  letI : Membership (Fin n) (Fin n) := ⟨fun l p => incP (e.symm l) (e.symm p) = true⟩
  { exists_point := fun l => by
      obtain ⟨p, hp⟩ := @Nondegenerate.exists_point P P ⟨fun l p => incP l p = true⟩ h.toNondegenerate (e.symm l)
      refine ⟨e p, ?_⟩
      change ¬ (incP (e.symm l) (e.symm (e p)) = true)
      rw [e.symm_apply_apply]
      exact hp
    exists_line := fun p => by
      obtain ⟨l, hl⟩ := @Nondegenerate.exists_line P P ⟨fun l p => incP l p = true⟩ h.toNondegenerate (e.symm p)
      refine ⟨e l, ?_⟩
      change ¬ (incP (e.symm (e l)) (e.symm p) = true)
      rw [e.symm_apply_apply]
      exact hl
    eq_or_eq := fun h11 h21 h12 h22 => by
      rcases @Nondegenerate.eq_or_eq P P ⟨fun l p => incP l p = true⟩ h.toNondegenerate _ _ _ _ h11 h21 h12 h22 with heq | heq
      · exact Or.inl (e.symm.injective heq)
      · exact Or.inr (e.symm.injective heq)
    mkLine := fun {p₁ p₂} hp =>
      e (@HasLines.mkLine P P ⟨fun l p => incP l p = true⟩
        (@ProjectivePlane.toHasLines P P ⟨fun l p => incP l p = true⟩ h) _ _ (e.symm.injective.ne hp))
    mkLine_ax := fun {p₁ p₂} hp => by
      have hax := @HasLines.mkLine_ax P P ⟨fun l p => incP l p = true⟩
        (@ProjectivePlane.toHasLines P P ⟨fun l p => incP l p = true⟩ h) _ _ (e.symm.injective.ne hp)
      change incP (e.symm (e _)) (e.symm p₁) = true ∧ incP (e.symm (e _)) (e.symm p₂) = true
      rw [e.symm_apply_apply]
      exact hax
    mkPoint := fun {l₁ l₂} hl =>
      e (@HasPoints.mkPoint P P ⟨fun l p => incP l p = true⟩ h.toHasPoints _ _ (e.symm.injective.ne hl))
    mkPoint_ax := fun {l₁ l₂} hl => by
      have hax := @HasPoints.mkPoint_ax P P ⟨fun l p => incP l p = true⟩ h.toHasPoints _ _ (e.symm.injective.ne hl)
      change incP (e.symm l₁) (e.symm (e _)) = true ∧ incP (e.symm l₂) (e.symm (e _)) = true
      rw [e.symm_apply_apply]
      exact hax
    exists_config := by
      obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, hc⟩ := @ProjectivePlane.exists_config P P ⟨fun l p => incP l p = true⟩ h
      refine ⟨e p₁, e p₂, e p₃, e l₁, e l₂, e l₃, ?_⟩
      change ¬ (incP (e.symm (e l₂)) (e.symm (e p₁)) = true) ∧
             ¬ (incP (e.symm (e l₃)) (e.symm (e p₁)) = true) ∧
             ¬ (incP (e.symm (e l₁)) (e.symm (e p₂)) = true) ∧
             (incP (e.symm (e l₂)) (e.symm (e p₂)) = true) ∧
             (incP (e.symm (e l₃)) (e.symm (e p₂)) = true) ∧
             ¬ (incP (e.symm (e l₁)) (e.symm (e p₃)) = true) ∧
             (incP (e.symm (e l₂)) (e.symm (e p₃)) = true) ∧
             ¬ (incP (e.symm (e l₃)) (e.symm (e p₃)) = true)
      simp only [e.symm_apply_apply]
      exact hc }

lemma isPlane_of_equiv {P : Type} {n : ℕ} (incP : P → P → Bool) (e : P ≃ Fin n)
    (h : @ProjectivePlane P P ⟨fun l p => incP l p = true⟩) :
    OMA.S_mo_433260.isPlane (fun l p => incP (e.symm l) (e.symm p)) :=
  ⟨planeOfEquiv incP e h⟩

/-! ### `F3 = ZMod 3` and the Hall quasifield `H9 = ZMod 3 × ZMod 3` -/

abbrev F3 := ZMod 3
abbrev H9 := F3 × F3

def qfF3 : QuasiField F3 where
  one := 1
  mul := (· * ·)
  ldiv a b := a * b
  one_ne_zero := by decide
  right_distrib x y z := add_mul x y z
  mul_ldiv := by decide
  ldiv_mul := by decide

def h9Mul (x y : H9) : H9 :=
  if y.2 = 0 then (x.1 * y.1, x.2 * y.1)
  else (x.1 * y.1 - x.2 * y.2 * (y.1 * y.1 + 1), x.1 * y.2 - x.2 * y.1)

def h9Inv (a : H9) : H9 :=
  if a.2 = 0 then (a.1, 0) else (-a.1, -a.2)

def h9Ldiv (a b : H9) : H9 := h9Mul (h9Inv a) b

def qfH9 : QuasiField H9 where
  one := (1, 0)
  mul := h9Mul
  ldiv := h9Ldiv
  one_ne_zero := by decide
  right_distrib x y z := by
    by_cases hz : z.2 = 0
    · ext <;> simp [h9Mul, hz] <;> ring
    · ext <;> simp [h9Mul, hz] <;> ring
  mul_ldiv := by decide
  ldiv_mul := by decide

/-! ### Subplane embedding `F3 → H9` -/

def emb (a : F3) : H9 := (a, 0)

lemma emb_injective : Function.Injective emb := fun _ _ h => congrArg Prod.fst h

def embPt : Pt F3 → Pt H9
  | Sum.inl (x, y) => Sum.inl (emb x, emb y)
  | Sum.inr (Sum.inl m) => Sum.inr (Sum.inl (emb m))
  | Sum.inr (Sum.inr ()) => Sum.inr (Sum.inr ())

lemma embPt_injective : Function.Injective embPt := by
  intro p₁ p₂ h
  cases p₁ with
  | inl xy₁ =>
    cases p₂ with
    | inl xy₂ =>
      simp only [embPt, Sum.inl.injEq, Prod.mk.injEq] at h
      exact congrArg Sum.inl (Prod.ext (emb_injective h.1) (emb_injective h.2))
    | inr q₂ => cases q₂ <;> simp [embPt] at h
  | inr q₁ =>
    cases q₁ with
    | inl m₁ =>
      cases p₂ with
      | inl _ => simp [embPt] at h
      | inr q₂ =>
        cases q₂ with
        | inl m₂ =>
          simp only [embPt, Sum.inr.injEq, Sum.inl.injEq] at h
          exact congrArg (fun m => Sum.inr (Sum.inl m)) (emb_injective h)
        | inr u => cases u; simp [embPt] at h
    | inr u₁ =>
      cases u₁
      cases p₂ with
      | inl _ => simp [embPt] at h
      | inr q₂ =>
        cases q₂ with
        | inl _ => simp [embPt] at h
        | inr u₂ => cases u₂; rfl

lemma inc_embPt (l p : Pt F3) : inc qfF3 l p = inc qfH9 (embPt l) (embPt p) := by
  cases l with
  | inl mk =>
    rcases mk with ⟨m, k⟩
    cases p with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      simp only [inc, embPt, qfF3, qfH9, h9Mul, emb, ↓reduceIte, Prod.mk_add_mk, add_zero,
        Prod.mk.injEq]
      exact decide_eq_decide.mpr (by simp)
    | inr q =>
      cases q with
      | inl m' => simp [inc, embPt, emb]
      | inr u => cases u; simp [inc, embPt]
  | inr r =>
    cases r with
    | inl c =>
      cases p with
      | inl xy => simp [inc, embPt, emb]
      | inr q => cases q <;> simp [inc, embPt]
    | inr u =>
      cases u
      cases p with
      | inl xy => simp [inc, embPt]
      | inr q => cases q <;> simp [inc, embPt]

/-! ### Two distinct Baer involutions from automorphisms of `H9` fixing `F3` -/

def phi0 (x : H9) : H9 := (x.1, -x.2)
def phi1 (x : H9) : H9 := (x.1 + x.2, -x.2)

def liftAut (φ : H9 → H9) (hinv : Function.Involutive φ) : Equiv.Perm (Pt H9) where
  toFun
    | Sum.inl (x, y) => Sum.inl (φ x, φ y)
    | Sum.inr (Sum.inl m) => Sum.inr (Sum.inl (φ m))
    | Sum.inr (Sum.inr ()) => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (x, y) => Sum.inl (φ x, φ y)
    | Sum.inr (Sum.inl m) => Sum.inr (Sum.inl (φ m))
    | Sum.inr (Sum.inr ()) => Sum.inr (Sum.inr ())
  left_inv p := by
    cases p with
    | inl xy => simp [hinv xy.1, hinv xy.2]
    | inr q => cases q with
      | inl m => simp [hinv m]
      | inr u => cases u; rfl
  right_inv p := by
    cases p with
    | inl xy => simp [hinv xy.1, hinv xy.2]
    | inr q => cases q with
      | inl m => simp [hinv m]
      | inr u => cases u; rfl

lemma liftAut_involutive (φ : H9 → H9) (hinv : Function.Involutive φ) :
    Function.Involutive (liftAut φ hinv) := (liftAut φ hinv).left_inv

lemma liftAut_preserves_inc (φ : H9 → H9) (hinv : Function.Involutive φ)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (h9Mul x y) = h9Mul (φ x) (φ y))
    (l p : Pt H9) :
    inc qfH9 (liftAut φ hinv l) (liftAut φ hinv p) = inc qfH9 l p := by
  have hinj : Function.Injective φ := hinv.injective
  cases l with
  | inl mk =>
    rcases mk with ⟨m, k⟩
    cases p with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      simp only [liftAut, Equiv.coe_fn_mk, inc, qfH9]
      exact decide_eq_decide.mpr (by rw [← hmul, ← hadd]; exact hinj.eq_iff)
    | inr q =>
      cases q with
      | inl m' =>
        simp only [liftAut, Equiv.coe_fn_mk, inc, decide_eq_decide]
        exact hinj.eq_iff
      | inr u => cases u; rfl
  | inr r =>
    cases r with
    | inl c =>
      cases p with
      | inl xy =>
        simp only [liftAut, Equiv.coe_fn_mk, inc, decide_eq_decide]
        exact hinj.eq_iff
      | inr q => cases q <;> rfl
    | inr u =>
      cases u
      cases p with
      | inl xy => rfl
      | inr q => cases q <;> rfl

lemma liftAut_fixes_iff (φ : H9 → H9) (hinv : Function.Involutive φ)
    (hfix : ∀ x, φ x = x ↔ x.2 = 0) (p : Pt H9) :
    liftAut φ hinv p = p ↔ p ∈ Set.range embPt := by
  cases p with
  | inl xy =>
    rcases xy with ⟨x, y⟩
    simp only [liftAut, Equiv.coe_fn_mk, Sum.inl.injEq, Prod.mk.injEq, hfix, Set.mem_range]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨Sum.inl (x.1, y.1), ?_⟩
      simp [embPt, emb, Prod.ext_iff, hx, hy]
    · rintro ⟨q, hq⟩
      cases q with
      | inl ab =>
        simp only [embPt, emb, Sum.inl.injEq, Prod.mk.injEq] at hq
        rw [← hq.1, ← hq.2]; exact ⟨rfl, rfl⟩
      | inr r => cases r <;> simp [embPt] at hq
  | inr q =>
    cases q with
    | inl m =>
      simp only [liftAut, Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq, hfix, Set.mem_range]
      constructor
      · intro hm
        refine ⟨Sum.inr (Sum.inl m.1), ?_⟩
        simp [embPt, emb, Prod.ext_iff, hm]
      · rintro ⟨q', hq'⟩
        cases q' with
        | inl _ => simp [embPt] at hq'
        | inr r =>
          cases r with
          | inl a =>
            simp only [embPt, emb, Sum.inr.injEq, Sum.inl.injEq] at hq'
            rw [← hq']
          | inr u => cases u; simp [embPt] at hq'
    | inr u =>
      cases u
      simp only [liftAut, Equiv.coe_fn_mk, true_iff, Set.mem_range]
      exact ⟨Sum.inr (Sum.inr ()), rfl⟩

lemma card_Pt_F3 : Fintype.card (Pt F3) = OMA.S_mo_433260.size 3 := by
  simp [Pt, F3, OMA.S_mo_433260.size]

lemma card_Pt_H9 : Fintype.card (Pt H9) = OMA.S_mo_433260.size (3 ^ 2) := by
  simp [Pt, H9, F3, OMA.S_mo_433260.size]

lemma fixes_of_aut (e13 : Pt F3 ≃ Fin (OMA.S_mo_433260.size 3))
    (e91 : Pt H9 ≃ Fin (OMA.S_mo_433260.size (3 ^ 2)))
    (φ : H9 → H9) (hinv : Function.Involutive φ)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (h9Mul x y) = h9Mul (φ x) (φ y))
    (hfix : ∀ x, φ x = x ↔ x.2 = 0) :
    OMA.S_mo_433260.fixes
      (fun l p => inc qfH9 (e91.symm l) (e91.symm p))
      (fun x => e91 (embPt (e13.symm x)))
      (e91.permCongr (liftAut φ hinv)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [liftAut_involutive φ hinv, Equiv.apply_symm_apply]
  · refine ⟨e91.permCongr (liftAut φ hinv), fun l p => ?_⟩
    simpa [Equiv.permCongr_apply] using
      liftAut_preserves_inc φ hinv hadd hmul (e91.symm l) (e91.symm p)
  · intro p
    have h1 : e91.permCongr (liftAut φ hinv) p = p ↔ liftAut φ hinv (e91.symm p) = e91.symm p := by
      simp only [Equiv.permCongr_apply]
      exact e91.eq_symm_apply.symm
    rw [h1, liftAut_fixes_iff φ hinv hfix]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨e13 q, by simp [hq]⟩
    · rintro ⟨x, hx⟩
      exact ⟨e13.symm x, by simpa using congrArg e91.symm hx⟩

end OMA_mo_433260

theorem OMA.solution : type_of% @OMA.S_mo_433260.main := by
  open OMA_mo_433260 in
  let e13 : Pt F3 ≃ Fin (OMA.S_mo_433260.size 3) := Fintype.equivFinOfCardEq card_Pt_F3
  let e91 : Pt H9 ≃ Fin (OMA.S_mo_433260.size (3 ^ 2)) := Fintype.equivFinOfCardEq card_Pt_H9
  have hinv0 : Function.Involutive phi0 := by intro x; revert x; decide
  have hadd0 : ∀ x y, phi0 (x + y) = phi0 x + phi0 y := by decide
  have hmul0 : ∀ x y, phi0 (h9Mul x y) = h9Mul (phi0 x) (phi0 y) := by decide
  have hfix0 : ∀ x, phi0 x = x ↔ x.2 = 0 := by decide
  have hinv1 : Function.Involutive phi1 := by intro x; revert x; decide
  have hadd1 : ∀ x y, phi1 (x + y) = phi1 x + phi1 y := by decide
  have hmul1 : ∀ x y, phi1 (h9Mul x y) = h9Mul (phi1 x) (phi1 y) := by decide
  have hfix1 : ∀ x, phi1 x = x ↔ x.2 = 0 := by decide
  refine ⟨3, by norm_num,
    fun l p => inc qfH9 (e91.symm l) (e91.symm p),
    fun l p => inc qfF3 (e13.symm l) (e13.symm p),
    fun x => e91 (embPt (e13.symm x)),
    fun x => e91 (embPt (e13.symm x)),
    e91.permCongr (liftAut phi0 hinv0),
    e91.permCongr (liftAut phi1 hinv1),
    isPlane_of_equiv (inc qfH9) e91 (mkProjectivePlane qfH9),
    isPlane_of_equiv (inc qfF3) e13 (mkProjectivePlane qfF3),
    e91.injective.comp (embPt_injective.comp e13.symm.injective),
    e91.injective.comp (embPt_injective.comp e13.symm.injective),
    fun l p => by simpa using inc_embPt (e13.symm l) (e13.symm p),
    ?_,
    fixes_of_aut e13 e91 phi0 hinv0 hadd0 hmul0 hfix0,
    fixes_of_aut e13 e91 phi1 hinv1 hadd1 hmul1 hfix1⟩
  intro h
  have hpt := congrArg (fun σ => σ (e91 (Sum.inr (Sum.inl (0, 1))))) h
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, liftAut,
    Equiv.coe_fn_mk, Sum.inr.injEq, Sum.inl.injEq] at hpt
  exact (by decide : phi0 (0, 1) ≠ phi1 (0, 1)) hpt
