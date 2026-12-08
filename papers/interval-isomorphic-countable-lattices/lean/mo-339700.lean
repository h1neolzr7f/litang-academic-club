import OMAStatements.S_mo_339700

namespace Mo339700

open Classical

/-! ### 1. Finite diamond posets `Diamond k` -/

inductive Diamond (k : ℕ) : Type
  | bot
  | mid (i : Fin k)
  | top
  deriving DecidableEq

namespace Diamond

def le {k : ℕ} : Diamond k → Diamond k → Prop
  | .bot, _ => True
  | _, .top => True
  | .mid i, .mid j => i = j
  | _, _ => False

instance instPartialOrder (k : ℕ) : PartialOrder (Diamond k) where
  le := Diamond.le
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [Diamond.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [Diamond.le]

def equivOption (k : ℕ) : Diamond k ≃ Option (Option (Fin k)) where
  toFun
    | .bot => none
    | .top => some none
    | .mid i => some (some i)
  invFun
    | none => .bot
    | some none => .top
    | some (some i) => .mid i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | i) <;> rfl

instance instFintype (k : ℕ) : Fintype (Diamond k) :=
  Fintype.ofEquiv _ (equivOption k).symm

instance instNonempty (k : ℕ) : Nonempty (Diamond k) := ⟨.bot⟩

lemma lt_iff {k : ℕ} (a b : Diamond k) :
    a < b ↔ (a = .bot ∧ b ≠ .bot) ∨ (b = .top ∧ a ≠ .top) := by
  rw [lt_iff_le_and_ne]
  cases a <;> cases b <;> simp [LE.le, Diamond.le]

lemma cast_le_iff {a b : ℕ} (h : a = b) {x y : Diamond a} :
    cast (congrArg Diamond h) x ≤ cast (congrArg Diamond h) y ↔ x ≤ y := by
  subst h; rfl

end Diamond

/-! ### 2. Diamond intervals as an order-theoretic invariant -/

def HasDiamond (α : Type*) [PartialOrder α] (k : ℕ) : Prop :=
  ∃ x y : α, x < y ∧
    (∀ z w, x < z → z < y → x < w → w < y → z ≤ w → z = w) ∧
    Nonempty (Fin k ≃ {z : α // x < z ∧ z < y})

lemma HasDiamond.of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {k : ℕ} (h : HasDiamond α k) : HasDiamond β k := by
  rcases h with ⟨x, y, hxy, hanti, ⟨he⟩⟩
  refine ⟨e x, e y, e.lt_iff_lt.mpr hxy, ?_, ⟨?_⟩⟩
  · intro z w hxz hzy hxw hwy hzw
    have h1 : x < e.symm z := by simpa using e.symm.lt_iff_lt.mpr hxz
    have h2 : e.symm z < y := by simpa using e.symm.lt_iff_lt.mpr hzy
    have h3 : x < e.symm w := by simpa using e.symm.lt_iff_lt.mpr hxw
    have h4 : e.symm w < y := by simpa using e.symm.lt_iff_lt.mpr hwy
    have h5 : e.symm z ≤ e.symm w := e.symm.le_iff_le.mpr hzw
    have heq := hanti _ _ h1 h2 h3 h4 h5
    simpa using congrArg e heq
  · refine he.trans
      { toFun := fun z => ⟨e z.1, e.lt_iff_lt.mpr z.2.1, e.lt_iff_lt.mpr z.2.2⟩
        invFun := fun w => ⟨e.symm w.1,
          by simpa using e.symm.lt_iff_lt.mpr w.2.1,
          by simpa using e.symm.lt_iff_lt.mpr w.2.2⟩
        left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
        right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1) }

lemma hasDiamond_diamond_iff {m k : ℕ} (hk : 3 ≤ k) :
    HasDiamond (Diamond m) k ↔ m = k := by
  constructor
  · rintro ⟨x, y, hxy, -, ⟨e⟩⟩
    have h0 := (e ⟨0, by omega⟩).2
    cases x <;> cases y
    · exact (lt_irrefl _ hxy).elim
    · rcases h0 with ⟨h1, h2⟩
      cases h : (e ⟨0, by omega⟩).1 <;> rw [h, Diamond.lt_iff] at h1 h2 <;> simp at h1 h2
    · let e' : {z : Diamond m // Diamond.bot < z ∧ z < Diamond.top} ≃ Fin m :=
        { toFun := fun z => match h : z.1 with
            | .mid i => i
            | .bot => False.elim (by have := z.2.1; rw [h] at this; exact lt_irrefl _ this)
            | .top => False.elim (by have := z.2.2; rw [h] at this; exact lt_irrefl _ this)
          invFun := fun i => ⟨.mid i, by simp [Diamond.lt_iff], by simp [Diamond.lt_iff]⟩
          left_inv := fun z => by
            rcases z with ⟨z, hz1, hz2⟩
            cases z
            · exact (lt_irrefl _ hz1).elim
            · rfl
            · exact (lt_irrefl _ hz2).elim
          right_inv := fun _ => rfl }
      have heq : Fintype.card (Fin k) = Fintype.card (Fin m) :=
        Fintype.card_congr (e.trans e')
      simpa using heq.symm
    · rw [Diamond.lt_iff] at hxy; simp at hxy
    · rw [Diamond.lt_iff] at hxy; simp at hxy
    · rcases h0 with ⟨h1, h2⟩
      cases h : (e ⟨0, by omega⟩).1 <;> rw [h, Diamond.lt_iff] at h1 h2 <;> simp at h1 h2
    · rw [Diamond.lt_iff] at hxy; simp at hxy
    · rw [Diamond.lt_iff] at hxy; simp at hxy
    · exact (lt_irrefl _ hxy).elim
  · rintro rfl
    refine ⟨.bot, .top, by simp [Diamond.lt_iff], ?_, ⟨?_⟩⟩
    · intro z w hz1 hz2 hw1 hw2 hzw
      cases z <;> cases w
      · exact (lt_irrefl _ hz1).elim
      · exact (lt_irrefl _ hz1).elim
      · exact (lt_irrefl _ hz1).elim
      · exact (lt_irrefl _ hw1).elim
      · exact congrArg Diamond.mid hzw
      · exact (lt_irrefl _ hw2).elim
      · exact (lt_irrefl _ hz2).elim
      · exact (lt_irrefl _ hz2).elim
      · exact (lt_irrefl _ hz2).elim
    · exact
        { toFun := fun i => ⟨.mid i, by simp [Diamond.lt_iff], by simp [Diamond.lt_iff]⟩
          invFun := fun z => match h : z.1 with
            | .mid i => i
            | .bot => False.elim (by have := z.2.1; rw [h] at this; exact lt_irrefl _ this)
            | .top => False.elim (by have := z.2.2; rw [h] at this; exact lt_irrefl _ this)
          left_inv := fun _ => rfl
          right_inv := fun z => by
            rcases z with ⟨z, hz1, hz2⟩
            cases z
            · exact (lt_irrefl _ hz1).elim
            · rfl
            · exact (lt_irrefl _ hz2).elim }

lemma pi_lt_update {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    (x : ∀ i, P i) (i₀ : ι) (a : P i₀) (h : x i₀ < a) :
    x < Function.update x i₀ a := by
  refine lt_of_le_of_ne (fun t => ?_) (fun heq => ne_of_lt h ?_)
  · by_cases ht : t = i₀
    · subst ht; simp [le_of_lt h]
    · simp [ht]
  · have := congrFun heq i₀; simpa using this

lemma pi_update_lt_update {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    (x : ∀ i, P i) (i₀ : ι) (a b : P i₀) (h : a < b) :
    Function.update x i₀ a < Function.update x i₀ b := by
  refine lt_of_le_of_ne (fun t => ?_) (fun heq => ne_of_lt h ?_)
  · by_cases ht : t = i₀
    · subst ht; simp [le_of_lt h]
    · simp [ht]
  · have := congrFun heq i₀; simpa using this

lemma hasDiamond_pi_elim {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    {k : ℕ} (hk : 3 ≤ k) (h : HasDiamond (∀ i, P i) k) :
    ∃ i, HasDiamond (P i) k := by
  rcases h with ⟨x, y, hxy, hanti, ⟨e⟩⟩
  have hle : x ≤ y := le_of_lt hxy
  have hne : x ≠ y := ne_of_lt hxy
  have hex : ∃ i, x i ≠ y i := by
    by_contra hall
    exact hne (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
  rcases hex with ⟨i₀, hi₀⟩
  have hlt₀ : x i₀ < y i₀ := lt_of_le_of_ne (hle i₀) hi₀
  have huniq : ∀ j, j ≠ i₀ → x j = y j := by
    intro j hji₀
    by_contra hne_j
    have hlt_j : x j < y j := lt_of_le_of_ne (hle j) hne_j
    have hno3 : ∀ l, l ≠ i₀ → l ≠ j → x l = y l := by
      intro l hli hlj
      by_contra hne_l
      let u := Function.update x i₀ (y i₀)
      let v := Function.update u j (y j)
      have hxu : x < u := pi_lt_update x i₀ (y i₀) hlt₀
      have huv : u < v := pi_lt_update u j (y j) (by simpa [u, hji₀] using hlt_j)
      have hvy : v < y := by
        refine lt_of_le_of_ne (fun t => ?_) (fun heq => hne_l ?_)
        · by_cases ht1 : t = j
          · subst ht1; simp [v]
          · by_cases ht2 : t = i₀
            · subst ht2; simp [v, u, ht1]
            · simp [v, u, ht1, ht2, hle t]
        · have := congrFun heq l; simpa [v, u, hlj, hli] using this
      exact ne_of_lt huv (hanti u v hxu (lt_trans huv hvy) (lt_trans hxu huv) hvy (le_of_lt huv))
    let u₁ := Function.update x i₀ (y i₀)
    let u₂ := Function.update x j (y j)
    have hu₁y : u₁ < y := by
      refine lt_of_le_of_ne (fun t => ?_) (fun heq => hne_j ?_)
      · by_cases ht : t = i₀
        · subst ht; simp [u₁]
        · simp [u₁, ht, hle t]
      · have := congrFun heq j; simpa [u₁, hji₀] using this
    have hu₂y : u₂ < y := by
      refine lt_of_le_of_ne (fun t => ?_) (fun heq => hi₀ ?_)
      · by_cases ht : t = j
        · subst ht; simp [u₂]
        · simp [u₂, ht, hle t]
      · have := congrFun heq i₀; simpa [u₂, hji₀.symm] using this
    have hmem : ∀ z : ∀ i, P i, x < z → z < y → z = u₁ ∨ z = u₂ := by
      intro z hxz hzy
      have hzi₀ : z i₀ = x i₀ ∨ z i₀ = y i₀ := by
        by_contra hmid
        have hne1 : z i₀ ≠ x i₀ := fun h => hmid (Or.inl h)
        have hne2 : z i₀ ≠ y i₀ := fun h => hmid (Or.inr h)
        have h1 : x i₀ < z i₀ := lt_of_le_of_ne (le_of_lt hxz i₀) hne1.symm
        have h2 : z i₀ < y i₀ := lt_of_le_of_ne (le_of_lt hzy i₀) hne2
        let w₁ := Function.update x i₀ (z i₀)
        have hxw₁ : x < w₁ := pi_lt_update x i₀ (z i₀) h1
        have hw₁u₁ : w₁ < u₁ := pi_update_lt_update x i₀ (z i₀) (y i₀) h2
        exact ne_of_lt hw₁u₁ (hanti w₁ u₁ hxw₁ (lt_trans hw₁u₁ hu₁y) (lt_trans hxw₁ hw₁u₁) hu₁y (le_of_lt hw₁u₁))
      have hzj : z j = x j ∨ z j = y j := by
        by_contra hmid
        have hne1 : z j ≠ x j := fun h => hmid (Or.inl h)
        have hne2 : z j ≠ y j := fun h => hmid (Or.inr h)
        have h1 : x j < z j := lt_of_le_of_ne (le_of_lt hxz j) hne1.symm
        have h2 : z j < y j := lt_of_le_of_ne (le_of_lt hzy j) hne2
        let w₂ := Function.update x j (z j)
        have hxw₂ : x < w₂ := pi_lt_update x j (z j) h1
        have hw₂u₂ : w₂ < u₂ := pi_update_lt_update x j (z j) (y j) h2
        exact ne_of_lt hw₂u₂ (hanti w₂ u₂ hxw₂ (lt_trans hw₂u₂ hu₂y) (lt_trans hxw₂ hw₂u₂) hu₂y (le_of_lt hw₂u₂))
      have hother : ∀ l, l ≠ i₀ → l ≠ j → z l = x l := by
        intro l hli hlj
        apply le_antisymm
        · rw [hno3 l hli hlj]; exact le_of_lt hzy l
        · exact le_of_lt hxz l
      rcases hzi₀ with hzi₀ | hzi₀ <;> rcases hzj with hzj | hzj
      · exfalso; apply ne_of_lt hxz; funext l
        by_cases h1 : l = i₀
        · subst h1; exact hzi₀.symm
        · by_cases h2 : l = j
          · subst h2; exact hzj.symm
          · exact (hother l h1 h2).symm
      · right; funext l
        by_cases h2 : l = j
        · subst h2; simp [u₂, hzj]
        · by_cases h1 : l = i₀
          · subst h1; simp [u₂, h2, hzi₀]
          · simp [u₂, h2, hother l h1 h2]
      · left; funext l
        by_cases h1 : l = i₀
        · subst h1; simp [u₁, hzi₀]
        · by_cases h2 : l = j
          · subst h2; simp [u₁, h1, hzj]
          · simp [u₁, h1, hother l h1 h2]
      · exfalso; apply ne_of_lt hzy; funext l
        by_cases h1 : l = i₀
        · subst h1; exact hzi₀
        · by_cases h2 : l = j
          · subst h2; exact hzj
          · rw [hother l h1 h2, hno3 l h1 h2]
    have h0 := hmem (e ⟨0, by omega⟩).1 (e ⟨0, by omega⟩).2.1 (e ⟨0, by omega⟩).2.2
    have h1 := hmem (e ⟨1, by omega⟩).1 (e ⟨1, by omega⟩).2.1 (e ⟨1, by omega⟩).2.2
    have h2 := hmem (e ⟨2, by omega⟩).1 (e ⟨2, by omega⟩).2.1 (e ⟨2, by omega⟩).2.2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (e.injective (Subtype.ext (h0.trans h1.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h0.trans h1.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h0.trans h2.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h1.trans h2.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h1.trans h2.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h0.trans h2.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h0.trans h1.symm))) (by simp [Fin.ext_iff])
    · exact absurd (e.injective (Subtype.ext (h0.trans h1.symm))) (by simp [Fin.ext_iff])
  have hupdate_lt_y : ∀ a : P i₀, a < y i₀ → Function.update x i₀ a < y := by
    intro a hay
    refine lt_of_le_of_ne (fun t => ?_) (fun heq => ne_of_lt hay ?_)
    · by_cases ht : t = i₀
      · subst ht; simp [le_of_lt hay]
      · simp [ht, huniq t ht]
    · have := congrFun heq i₀; simpa using this
  refine ⟨i₀, x i₀, y i₀, hlt₀, ?_, ⟨?_⟩⟩
  · intro a b hxa hay hxb hby hab
    have huab : Function.update x i₀ a ≤ Function.update x i₀ b := fun t => by
      by_cases ht : t = i₀
      · subst ht; simp [hab]
      · simp [ht]
    have heq := hanti _ _ (pi_lt_update x i₀ a hxa) (hupdate_lt_y a hay)
      (pi_lt_update x i₀ b hxb) (hupdate_lt_y b hby) huab
    have := congrFun heq i₀
    simpa using this
  · refine e.trans
      { toFun := fun z => ⟨z.1 i₀,
          lt_of_le_of_ne (le_of_lt z.2.1 i₀) (fun heq => ne_of_lt z.2.1 (funext fun t => by
            by_cases ht : t = i₀
            · subst ht; exact heq
            · exact le_antisymm (le_of_lt z.2.1 t) (by rw [huniq t ht]; exact le_of_lt z.2.2 t))),
          lt_of_le_of_ne (le_of_lt z.2.2 i₀) (fun heq => ne_of_lt z.2.2 (funext fun t => by
            by_cases ht : t = i₀
            · subst ht; exact heq
            · rw [← huniq t ht]
              exact le_antisymm (by rw [huniq t ht]; exact le_of_lt z.2.2 t) (le_of_lt z.2.1 t)))⟩
        invFun := fun a => ⟨Function.update x i₀ a.1, pi_lt_update x i₀ a.1 a.2.1, hupdate_lt_y a.1 a.2.2⟩
        left_inv := fun z => Subtype.ext (funext fun t => by
          by_cases ht : t = i₀
          · subst ht; simp
          · simp only [Function.update_of_ne ht]
            exact (le_antisymm (by rw [huniq t ht]; exact le_of_lt z.2.2 t) (le_of_lt z.2.1 t)).symm)
        right_inv := fun a => Subtype.ext (by simp) }

lemma hasDiamond_pi_intro {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    [∀ i, Nonempty (P i)] {k : ℕ} (i₀ : ι) (h : HasDiamond (P i₀) k) :
    HasDiamond (∀ i, P i) k := by
  rcases h with ⟨a, b, hab, hanti, ⟨e⟩⟩
  let base : ∀ i, P i := fun i => Classical.arbitrary (P i)
  let x := Function.update base i₀ a
  let y := Function.update base i₀ b
  have hxy : x < y := pi_update_lt_update base i₀ a b hab
  have hfix : ∀ z : ∀ i, P i, x < z → z < y → ∀ t, t ≠ i₀ → z t = base t := by
    intro z hxz hzy t ht
    have h1 : base t ≤ z t := by simpa [x, ht] using le_of_lt hxz t
    have h2 : z t ≤ base t := by simpa [y, ht] using le_of_lt hzy t
    exact le_antisymm h2 h1
  refine ⟨x, y, hxy, ?_, ⟨?_⟩⟩
  · intro z w hxz hzy hxw hwy hzw
    have hza : a < z i₀ := lt_of_le_of_ne
      (by simpa [x] using le_of_lt hxz i₀)
      (fun heq => ne_of_lt hxz (funext fun t => by
        by_cases ht : t = i₀
        · subst ht; simpa [x] using heq
        · simp [x, ht, hfix z hxz hzy t ht]))
    have hzb : z i₀ < b := lt_of_le_of_ne
      (by simpa [y] using le_of_lt hzy i₀)
      (fun heq => ne_of_lt hzy (funext fun t => by
        by_cases ht : t = i₀
        · subst ht; simpa [y] using heq
        · simp [y, ht, hfix z hxz hzy t ht]))
    have hwa : a < w i₀ := lt_of_le_of_ne
      (by simpa [x] using le_of_lt hxw i₀)
      (fun heq => ne_of_lt hxw (funext fun t => by
        by_cases ht : t = i₀
        · subst ht; simpa [x] using heq
        · simp [x, ht, hfix w hxw hwy t ht]))
    have hwb : w i₀ < b := lt_of_le_of_ne
      (by simpa [y] using le_of_lt hwy i₀)
      (fun heq => ne_of_lt hwy (funext fun t => by
        by_cases ht : t = i₀
        · subst ht; simpa [y] using heq
        · simp [y, ht, hfix w hxw hwy t ht]))
    have heq₀ := hanti (z i₀) (w i₀) hza hzb hwa hwb (hzw i₀)
    funext t
    by_cases ht : t = i₀
    · subst ht; exact heq₀
    · rw [hfix z hxz hzy t ht, hfix w hxw hwy t ht]
  · refine e.trans
      { toFun := fun c => ⟨Function.update base i₀ c.1,
          pi_update_lt_update base i₀ a c.1 c.2.1,
          pi_update_lt_update base i₀ c.1 b c.2.2⟩
        invFun := fun z => ⟨z.1 i₀,
          lt_of_le_of_ne
            (by simpa [x] using le_of_lt z.2.1 i₀)
            (fun heq => ne_of_lt z.2.1 (funext fun t => by
              by_cases ht : t = i₀
              · subst ht; simpa [x] using heq
              · simp [x, ht, hfix z.1 z.2.1 z.2.2 t ht])),
          lt_of_le_of_ne
            (by simpa [y] using le_of_lt z.2.2 i₀)
            (fun heq => ne_of_lt z.2.2 (funext fun t => by
              by_cases ht : t = i₀
              · subst ht; simpa [y] using heq
              · simp [y, ht, hfix z.1 z.2.1 z.2.2 t ht]))⟩
        left_inv := fun _ => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (funext fun t => by
          by_cases ht : t = i₀
          · subst ht; simp
          · simp [ht, (hfix z.1 z.2.1 z.2.2 t ht).symm]) }

lemma hasDiamond_convex_elim {α : Type*} [PartialOrder α] {C : Set α}
    (hconv : ∀ x ∈ C, ∀ z ∈ C, ∀ y, x ≤ y → y ≤ z → y ∈ C)
    {k : ℕ} (h : HasDiamond C k) : HasDiamond α k := by
  rcases h with ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hanti, ⟨e⟩⟩
  refine ⟨x, y, hxy, ?_, ⟨?_⟩⟩
  · intro z w hxz hzy hxw hwy hzw
    have hzC : z ∈ C := hconv x hx y hy z (le_of_lt hxz) (le_of_lt hzy)
    have hwC : w ∈ C := hconv x hx y hy w (le_of_lt hxw) (le_of_lt hwy)
    exact congrArg Subtype.val (hanti ⟨z, hzC⟩ ⟨w, hwC⟩ hxz hzy hxw hwy hzw)
  · refine e.trans
      { toFun := fun z => ⟨z.1.1, z.2.1, z.2.2⟩
        invFun := fun z => ⟨⟨z.1, hconv x hx y hy z.1 (le_of_lt z.2.1) (le_of_lt z.2.2)⟩, z.2.1, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-! ### 3. The family `Spec S` of finite convex subsets of finite products of diamonds -/

def Allowed (S : Set ℕ) : Set ℕ := {k | k = 0 ∨ ∃ s ∈ S, k = s + 3}

abbrev ProdPoset (ks : List ℕ) : Type := (i : Fin ks.length) → Diamond (ks.get i)

structure Spec (S : Set ℕ) : Type where
  ks : List ℕ
  hks : ∀ k ∈ ks, k ∈ Allowed S
  C : Finset (ProdPoset ks)
  hne : C.Nonempty
  hconv : ∀ x ∈ C, ∀ z ∈ C, ∀ y, x ≤ y → y ≤ z → y ∈ C

namespace Spec

abbrev Carrier {S : Set ℕ} (sp : Spec S) : Type := {x : ProdPoset sp.ks // x ∈ sp.C}

lemma cast_carrier_le_iff {S : Set ℕ} {a b : Spec S} (h : a = b) {x y : a.Carrier} :
    cast (congrArg Spec.Carrier h) x ≤ cast (congrArg Spec.Carrier h) y ↔ x ≤ y := by
  subst h; rfl

instance {S : Set ℕ} (sp : Spec S) : Nonempty sp.Carrier :=
  ⟨⟨sp.hne.choose, sp.hne.choose_spec⟩⟩

def unitSpec (S : Set ℕ) : Spec S where
  ks := []
  hks := by simp
  C := Finset.univ
  hne := ⟨fun i : Fin ([] : List ℕ).length => i.elim0, Finset.mem_univ _⟩
  hconv := by intros; exact Finset.mem_univ _

def singleSpec {S : Set ℕ} (k : ℕ) (hk : k ∈ Allowed S) : Spec S where
  ks := [k]
  hks := by simp [hk]
  C := Finset.univ
  hne := ⟨fun _ => .bot, Finset.mem_univ _⟩
  hconv := by intros; exact Finset.mem_univ _

def singleSpecEquiv {S : Set ℕ} (k : ℕ) (hk : k ∈ Allowed S) :
    (singleSpec k hk).Carrier ≃o Diamond k where
  toFun x := x.1 ⟨0, by simp [singleSpec]⟩
  invFun d := ⟨fun i => by
    have hi : i = ⟨0, by simp [singleSpec]⟩ := Fin.ext (by have := i.2; simp [singleSpec] at this; omega)
    subst hi
    exact d, Finset.mem_univ _⟩
  left_inv x := Subtype.ext (funext fun i => by
    have hi : i = ⟨0, by simp [singleSpec]⟩ := Fin.ext (by have := i.2; simp [singleSpec] at this; omega)
    subst hi
    rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    constructor
    · intro h i
      have hi : i = ⟨0, by simp [singleSpec]⟩ := Fin.ext (by have := i.2; simp [singleSpec] at this; omega)
      subst hi
      exact h
    · intro h
      exact h ⟨0, by simp [singleSpec]⟩

instance instCountable (S : Set ℕ) : Countable (Spec S) := by
  let f : Spec S → Σ ks : List ℕ, Finset (ProdPoset ks) := fun sp => ⟨sp.ks, sp.C⟩
  have hf : Function.Injective f := by
    intro a b hab
    cases a; cases b
    simp only [f, Sigma.mk.inj_iff] at hab
    rcases hab with ⟨rfl, hC⟩
    rw [heq_eq_eq] at hC
    subst hC
    rfl
  exact hf.countable

instance instNonempty (S : Set ℕ) : Nonempty (Spec S) := ⟨unitSpec S⟩

lemma cast_diamond_eq_of_fin {ks : List ℕ} (q : ProdPoset ks) {i j : Fin ks.length}
    (hij : i = j) (h : ks.get i = ks.get j := congrArg ks.get hij) :
    cast (congrArg Diamond h) (q i) = q j := by
  subst hij; rfl

def prodPosetAppendEquiv (ks₁ ks₂ : List ℕ) :
    ProdPoset ks₁ × ProdPoset ks₂ ≃o ProdPoset (ks₁ ++ ks₂) :=
  let toF : ProdPoset ks₁ × ProdPoset ks₂ → ProdPoset (ks₁ ++ ks₂) := fun p i =>
    if h : i.val < ks₁.length then
      cast (congrArg Diamond (by simp [List.get_eq_getElem, List.getElem_append_left h])) (p.1 ⟨i.val, h⟩)
    else
      cast (congrArg Diamond (by simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt h)]))
        (p.2 ⟨i.val - ks₁.length, by have := i.isLt; simp at this; omega⟩)
  let invF : ProdPoset (ks₁ ++ ks₂) → ProdPoset ks₁ × ProdPoset ks₂ := fun q =>
    (fun i => cast (congrArg Diamond (by simp [List.get_eq_getElem, List.getElem_append_left i.isLt]))
        (q ⟨i.val, by simp; omega⟩),
     fun j => cast (congrArg Diamond (by
        have hge : ks₁.length ≤ ks₁.length + j.val := Nat.le_add_right _ _
        simp [List.get_eq_getElem, List.getElem_append_right hge]))
        (q ⟨ks₁.length + j.val, by simp⟩))
  { toFun := toF
    invFun := invF
    left_inv := fun p => by
      ext i
      · simp only [invF, toF, i.isLt, ↓reduceDIte, cast_cast, cast_eq]
      · have hnot : ¬ (ks₁.length + i.val < ks₁.length) := by omega
        simp only [invF, toF, hnot, ↓reduceDIte, cast_cast]
        exact cast_diamond_eq_of_fin p.2 (Fin.ext (Nat.add_sub_cancel_left _ _))
    right_inv := fun q => by
      funext i
      by_cases h : i.val < ks₁.length
      · simp only [toF, invF, h, ↓reduceDIte, cast_cast, cast_eq]
      · simp only [toF, invF, h, ↓reduceDIte, cast_cast]
        exact cast_diamond_eq_of_fin q (Fin.ext (show ks₁.length + (i.val - ks₁.length) = i.val by omega))
    map_rel_iff' := fun {p q} => by
      change toF p ≤ toF q ↔ p ≤ q
      constructor
      · intro h
        constructor
        · intro i
          have hi := h ⟨i.val, by simp; omega⟩
          simp only [toF, i.isLt, ↓reduceDIte] at hi
          exact (Diamond.cast_le_iff (by simp [List.get_eq_getElem, List.getElem_append_left i.isLt])).mp hi
        · intro j
          have hj := h ⟨ks₁.length + j.val, by simp⟩
          have hnot : ¬ (ks₁.length + j.val < ks₁.length) := by omega
          simp only [toF, hnot, ↓reduceDIte] at hj
          have hfin : (⟨ks₁.length + j.val - ks₁.length, by omega⟩ : Fin ks₂.length) = j :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          have hj' := (Diamond.cast_le_iff (by
            simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt hnot)])).mp hj
          rw [hfin] at hj'
          exact hj'
      · rintro ⟨h1, h2⟩ i
        by_cases h : i.val < ks₁.length
        · simp only [toF, h, ↓reduceDIte]
          exact (Diamond.cast_le_iff (by simp [List.get_eq_getElem, List.getElem_append_left h])).mpr (h1 ⟨i.val, h⟩)
        · simp only [toF, h, ↓reduceDIte]
          exact (Diamond.cast_le_iff (by
            simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt h)])).mpr
              (h2 ⟨i.val - ks₁.length, by have := i.isLt; simp at this; omega⟩) }

noncomputable def prod {S : Set ℕ} (a b : Spec S) : Spec S where
  ks := a.ks ++ b.ks
  hks := by
    intro k hk
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · exact a.hks k hk
    · exact b.hks k hk
  C := Finset.univ.filter (fun q =>
    ((prodPosetAppendEquiv a.ks b.ks).symm q).1 ∈ a.C ∧
    ((prodPosetAppendEquiv a.ks b.ks).symm q).2 ∈ b.C)
  hne := by
    rcases a.hne with ⟨x, hx⟩
    rcases b.hne with ⟨y, hy⟩
    refine ⟨prodPosetAppendEquiv a.ks b.ks (x, y), ?_⟩
    simp [hx, hy]
  hconv := by
    intro x hx z hz y hxy hyz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hz ⊢
    let e := (prodPosetAppendEquiv a.ks b.ks).symm
    have h1 : e x ≤ e y := e.le_iff_le.mpr hxy
    have h2 : e y ≤ e z := e.le_iff_le.mpr hyz
    exact ⟨a.hconv _ hx.1 _ hz.1 _ h1.1 h2.1, b.hconv _ hx.2 _ hz.2 _ h1.2 h2.2⟩

lemma mem_prod_C {S : Set ℕ} (a b : Spec S) (q : ProdPoset (a.ks ++ b.ks)) :
    q ∈ (prod a b).C ↔
      ((prodPosetAppendEquiv a.ks b.ks).symm q).1 ∈ a.C ∧
      ((prodPosetAppendEquiv a.ks b.ks).symm q).2 ∈ b.C :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q))

noncomputable def prodEquiv {S : Set ℕ} (a b : Spec S) : a.Carrier × b.Carrier ≃o (prod a b).Carrier where
  toFun p := ⟨prodPosetAppendEquiv a.ks b.ks (p.1.1, p.2.1),
    (mem_prod_C a b _).mpr (by simp [p.1.2, p.2.2])⟩
  invFun q :=
    (⟨((prodPosetAppendEquiv a.ks b.ks).symm q.1).1, ((mem_prod_C a b q.1).mp q.2).1⟩,
     ⟨((prodPosetAppendEquiv a.ks b.ks).symm q.1).2, ((mem_prod_C a b q.1).mp q.2).2⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp
  right_inv q := by
    apply Subtype.ext
    exact (prodPosetAppendEquiv a.ks b.ks).apply_symm_apply q.1
  map_rel_iff' := fun {p q} => by
    change prodPosetAppendEquiv a.ks b.ks (p.1.1, p.2.1) ≤ prodPosetAppendEquiv a.ks b.ks (q.1.1, q.2.1) ↔ _
    rw [(prodPosetAppendEquiv a.ks b.ks).le_iff_le]
    rfl

noncomputable def subConvex {S : Set ℕ} (sp : Spec S) (D : Set sp.Carrier)
    (hne : D.Nonempty) (hconv : ∀ x ∈ D, ∀ z ∈ D, ∀ y, x ≤ y → y ≤ z → y ∈ D) : Spec S where
  ks := sp.ks
  hks := sp.hks
  C := Finset.univ.filter (fun p => ∃ h : p ∈ sp.C, (⟨p, h⟩ : sp.Carrier) ∈ D)
  hne := by
    rcases hne with ⟨⟨p, hp⟩, hD⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨hp, hD⟩⟩⟩
  hconv := by
    intro x hx z hz y hxy hyz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hz ⊢
    rcases hx with ⟨hxC, hxD⟩
    rcases hz with ⟨hzC, hzD⟩
    have hyC : y ∈ sp.C := sp.hconv x hxC z hzC y hxy hyz
    exact ⟨hyC, hconv ⟨x, hxC⟩ hxD ⟨z, hzC⟩ hzD ⟨y, hyC⟩ hxy hyz⟩

lemma mem_subConvex_C {S : Set ℕ} (sp : Spec S) (D : Set sp.Carrier)
    (hne : D.Nonempty) (hconv : ∀ x ∈ D, ∀ z ∈ D, ∀ y, x ≤ y → y ≤ z → y ∈ D)
    (p : ProdPoset sp.ks) :
    p ∈ (subConvex sp D hne hconv).C ↔ ∃ h : p ∈ sp.C, (⟨p, h⟩ : sp.Carrier) ∈ D :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

noncomputable def subConvexEquiv {S : Set ℕ} (sp : Spec S) (D : Set sp.Carrier)
    (hne : D.Nonempty) (hconv : ∀ x ∈ D, ∀ z ∈ D, ∀ y, x ≤ y → y ≤ z → y ∈ D) :
    D ≃o (subConvex sp D hne hconv).Carrier where
  toFun x := ⟨x.1.1, (mem_subConvex_C sp D hne hconv x.1.1).mpr ⟨x.1.2, x.2⟩⟩
  invFun y :=
    have hy := (mem_subConvex_C sp D hne hconv y.1).mp y.2
    ⟨⟨y.1, hy.1⟩, hy.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; rfl

end Spec

/-! ### 4. The countable product poset `X S` and its lattice `L S` of finitely-supported upper sets -/

noncomputable def surjSpec (S : Set ℕ) : ℕ → Spec S :=
  (exists_surjective_nat (Spec S)).choose

lemma surjSpec_surjective (S : Set ℕ) : Function.Surjective (surjSpec S) :=
  (exists_surjective_nat (Spec S)).choose_spec

noncomputable def seq (S : Set ℕ) (n : ℕ) : Spec S :=
  surjSpec S (Nat.unpair n).1

lemma infinite_fiber_seq (S : Set ℕ) (sp : Spec S) : Infinite {n : ℕ // seq S n = sp} := by
  rcases surjSpec_surjective S sp with ⟨a, ha⟩
  refine Infinite.of_injective (fun b : ℕ => ⟨Nat.pair a b, by simp [seq, ha]⟩) ?_
  intro b₁ b₂ h
  have := congrArg (fun x : {n : ℕ // seq S n = sp} => (Nat.unpair x.1).2) h
  simpa using this

abbrev X (S : Set ℕ) : Type := (n : ℕ) → (seq S n).Carrier

def FinSupp {S : Set ℕ} (U : Set (X S)) : Prop :=
  ∃ N : ℕ, ∀ x y : X S, (∀ i < N, x i = y i) → (x ∈ U ↔ y ∈ U)

lemma finSupp_biInter {S : Set ℕ} {ι : Type*} (s : Finset ι) (g : ι → Set (X S))
    (hg : ∀ i ∈ s, FinSupp (g i)) : FinSupp (⋂ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a t hat ih =>
    rcases hg a (Finset.mem_insert_self a t) with ⟨N₁, h₁⟩
    rcases ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) with ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun x y hxy => ?_⟩
    have ha := h₁ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _)))
    have ht := h₂ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _)))
    simp only [Set.mem_iInter, Finset.mem_insert] at ht ⊢
    constructor
    · intro hall i hi
      rcases hi with hia | hi
      · rw [hia]; exact ha.mp (hall a (Or.inl rfl))
      · exact (ht.mp (fun j hj => hall j (Or.inr hj))) i hi
    · intro hall i hi
      rcases hi with hia | hi
      · rw [hia]; exact ha.mpr (hall a (Or.inl rfl))
      · exact (ht.mpr (fun j hj => hall j (Or.inr hj))) i hi

lemma finSupp_biUnion {S : Set ℕ} {ι : Type*} (s : Finset ι) (g : ι → Set (X S))
    (hg : ∀ i ∈ s, FinSupp (g i)) : FinSupp (⋃ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a t hat ih =>
    rcases hg a (Finset.mem_insert_self a t) with ⟨N₁, h₁⟩
    rcases ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) with ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun x y hxy => ?_⟩
    have ha := h₁ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _)))
    have ht := h₂ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _)))
    simp only [Set.mem_iUnion, Finset.mem_insert] at ht ⊢
    constructor
    · rintro ⟨i, hia | hi, hxi⟩
      · rw [hia] at hxi; exact ⟨a, Or.inl rfl, ha.mp hxi⟩
      · rcases ht.mp ⟨i, hi, hxi⟩ with ⟨j, hj, hyj⟩
        exact ⟨j, Or.inr hj, hyj⟩
    · rintro ⟨i, hia | hi, hyi⟩
      · rw [hia] at hyi; exact ⟨a, Or.inl rfl, ha.mpr hyi⟩
      · rcases ht.mpr ⟨i, hi, hyi⟩ with ⟨j, hj, hxj⟩
        exact ⟨j, Or.inr hj, hxj⟩

structure L (S : Set ℕ) : Type where
  carrier : Set (X S)
  upper : ∀ x y : X S, x ≤ y → x ∈ carrier → y ∈ carrier
  supp : FinSupp carrier

namespace L

lemma ext {S : Set ℕ} {U V : L S} (h : U.carrier = V.carrier) : U = V := by
  cases U; cases V; simp_all

instance instLattice (S : Set ℕ) : Lattice (L S) where
  le U V := U.carrier ⊆ V.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := ext (Set.Subset.antisymm h1 h2)
  sup U V :=
    { carrier := U.carrier ∪ V.carrier
      upper := fun x y hxy hx => hx.elim (fun h => Or.inl (U.upper x y hxy h)) (fun h => Or.inr (V.upper x y hxy h))
      supp := by
        rcases U.supp with ⟨N₁, h₁⟩
        rcases V.supp with ⟨N₂, h₂⟩
        refine ⟨max N₁ N₂, fun x y hxy => ?_⟩
        have h1 := h₁ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _)))
        have h2 := h₂ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _)))
        simp [h1, h2] }
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf U V :=
    { carrier := U.carrier ∩ V.carrier
      upper := fun x y hxy hx => ⟨U.upper x y hxy hx.1, V.upper x y hxy hx.2⟩
      supp := by
        rcases U.supp with ⟨N₁, h₁⟩
        rcases V.supp with ⟨N₂, h₂⟩
        refine ⟨max N₁ N₂, fun x y hxy => ?_⟩
        have h1 := h₁ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _)))
        have h2 := h₂ x y (fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _)))
        simp [h1, h2] }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

def botElem (S : Set ℕ) : L S where
  carrier := ∅
  upper := by simp
  supp := ⟨0, by simp⟩

def topElem (S : Set ℕ) : L S where
  carrier := Set.univ
  upper := by simp
  supp := ⟨0, by simp⟩

abbrev Pref (S : Set ℕ) (N : ℕ) : Type := (i : Fin N) → (seq S i).Carrier

def lift {S : Set ℕ} (N : ℕ) (B : Set (Pref S N))
    (hB : ∀ u v : Pref S N, u ≤ v → u ∈ B → v ∈ B) : L S where
  carrier := {x : X S | (fun i : Fin N => x i.1) ∈ B}
  upper := fun x y hxy hx => hB _ _ (fun i => hxy i.1) hx
  supp := ⟨N, fun x y hxy => by
    have : (fun i : Fin N => x i.1) = (fun i : Fin N => y i.1) := funext fun i => hxy i.1 i.2
    simp [this]⟩

lemma countable_L (S : Set ℕ) : Countable (L S) := by
  let f : (Σ N : ℕ, Set (Pref S N)) → Set (X S) :=
    fun ⟨N, B⟩ => {x : X S | (fun i : Fin N => x i.1) ∈ B}
  have hsub : ∀ U : L S, ∃ p : Σ N : ℕ, Set (Pref S N), f p = U.carrier := by
    intro U
    rcases U.supp with ⟨N, hN⟩
    let base : X S := fun n => Classical.arbitrary (seq S n).Carrier
    let B : Set (Pref S N) := {u | (fun n => if h : n < N then u ⟨n, h⟩ else base n) ∈ U.carrier}
    refine ⟨⟨N, B⟩, ?_⟩
    ext x
    exact hN _ x (fun i hi => by simp [hi])
  have : ∀ N : ℕ, Finite (Set (Pref S N)) := fun _ => inferInstance
  have : Countable (Σ N : ℕ, Set (Pref S N)) := inferInstance
  let g : L S → Σ N : ℕ, Set (Pref S N) := fun U => (hsub U).choose
  have hg : Function.Injective g := by
    intro U V hUV
    apply L.ext
    have hU : f (g U) = U.carrier := (hsub U).choose_spec
    have hV : f (g V) = V.carrier := (hsub V).choose_spec
    rw [← hU, ← hV, hUV]
  exact hg.countable

lemma infinite_L (S : Set ℕ) : Infinite (L S) := by
  let sp0 : Spec S := Spec.singleSpec 0 (Or.inl rfl)
  have : Infinite {n : ℕ // seq S n = sp0} := infinite_fiber_seq S sp0
  let e0 := Spec.singleSpecEquiv (S := S) 0 (Or.inl rfl)
  let top0 : sp0.Carrier := e0.symm .top
  let bot0 : sp0.Carrier := e0.symm .bot
  have hnotle : ¬ (top0 ≤ bot0) := by
    intro h
    have : (Diamond.top : Diamond 0) ≤ Diamond.bot := by
      simpa [top0, bot0] using e0.le_iff_le.mpr h
    exact this
  let emb : {n : ℕ // seq S n = sp0} → L S := fun ⟨n, hn⟩ =>
    { carrier := {x : X S | top0 ≤ cast (congrArg Spec.Carrier hn) (x n)}
      upper := fun x y hxy hx => by
        change top0 ≤ cast (congrArg Spec.Carrier hn) (x n) at hx
        change top0 ≤ cast (congrArg Spec.Carrier hn) (y n)
        refine le_trans hx ?_
        exact (Spec.cast_carrier_le_iff hn).mpr (hxy n)
      supp := ⟨n + 1, fun x y hxy => by
        have h := hxy n (Nat.lt_succ_self n)
        simp [h]⟩ }
  refine Infinite.of_injective emb ?_
  rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ heq
  by_contra hne_n
  have hne_val : n₁ ≠ n₂ := fun h => hne_n (Subtype.ext h)
  let x : X S := fun m =>
    if h1 : m = n₁ then cast (congrArg Spec.Carrier (by rw [h1, hn₁])) top0
    else if h2 : m = n₂ then cast (congrArg Spec.Carrier (by rw [h2, hn₂])) bot0
    else Classical.arbitrary (seq S m).Carrier
  have hx1 : x ∈ (emb ⟨n₁, hn₁⟩).carrier := by
    change top0 ≤ cast (congrArg Spec.Carrier hn₁) (x n₁)
    simp only [x, ↓reduceDIte, cast_cast, cast_eq]
    exact le_rfl
  have hx2 : x ∈ (emb ⟨n₂, hn₂⟩).carrier := by
    rw [← heq]; exact hx1
  change top0 ≤ cast (congrArg Spec.Carrier hn₂) (x n₂) at hx2
  simp only [x, hne_val.symm, ↓reduceDIte, cast_cast, cast_eq] at hx2
  exact hnotle hx2

end L

/-! ### 5. Interval-isomorphism of `L S` -/

def orderIsoProdCongr {α₁ α₂ β₁ β₂ : Type*}
    [LE α₁] [LE α₂] [LE β₁] [LE β₂]
    (e₁ : α₁ ≃o α₂) (e₂ : β₁ ≃o β₂) : (α₁ × β₁) ≃o (α₂ × β₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_rel_iff' := fun {p q} => by
    change (e₁ p.1 ≤ e₁ q.1 ∧ e₂ p.2 ≤ e₂ q.2) ↔ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)
    rw [e₁.le_iff_le, e₂.le_iff_le]

noncomputable def prodPrefix {S : Set ℕ} : (N : ℕ) →
    Σ sp : Spec S, L.Pref S N ≃o sp.Carrier
  | 0 => ⟨Spec.unitSpec S,
      { toFun := fun _ => ⟨fun i : Fin ([] : List ℕ).length => i.elim0, Finset.mem_univ _⟩
        invFun := fun _ i => i.elim0
        left_inv := fun _ => funext fun i => i.elim0
        right_inv := fun _ => Subtype.ext (funext fun i : Fin ([] : List ℕ).length => i.elim0)
        map_rel_iff' := by
          intro _ _
          constructor
          · intro _ i; exact i.elim0
          · intro _ i; exact (i : Fin 0).elim0 }⟩
  | N + 1 =>
    let prev := prodPrefix (S := S) N
    let sp := Spec.prod prev.1 (seq S N)
    let splitEquiv : L.Pref S (N + 1) ≃o L.Pref S N × (seq S N).Carrier :=
      { toFun := fun u => (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩, u ⟨N, Nat.lt_succ_self N⟩)
        invFun := fun p i =>
          if h : i.1 < N then p.1 ⟨i.1, h⟩
          else cast (congrArg (fun k => (seq S k).Carrier) (by have := i.2; omega : N = i.1)) p.2
        left_inv := fun u => funext fun i => by
          by_cases h : i.1 < N
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have hi : N = i.1 := by have := i.2; omega
            have hfin : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = i := Fin.ext hi
            cases hfin
            rfl
        right_inv := fun p => by
          apply Prod.ext
          · funext i; simp [i.2]
          · simp
        map_rel_iff' := fun {a b} => by
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases h : i.1 < N
            · exact h1 ⟨i.1, h⟩
            · have hi : N = i.1 := by have := i.2; omega
              have hfin : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = i := Fin.ext hi
              cases hfin
              exact h2
          · intro h
            exact ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h ⟨N, Nat.lt_succ_self N⟩⟩ }
    ⟨sp, splitEquiv.trans ((orderIsoProdCongr prev.2 (OrderIso.refl _)).trans (Spec.prodEquiv prev.1 (seq S N)))⟩

lemma exists_reindexing {S : Set ℕ} (N : ℕ) (sp₀ : Spec S) :
    ∃ σ : Option {n : ℕ // N ≤ n} ≃ ℕ,
      seq S (σ none) = sp₀ ∧ ∀ n : {n : ℕ // N ≤ n}, seq S (σ (some n)) = seq S n.1 := by
  let f : Option {n : ℕ // N ≤ n} → Spec S
    | none => sp₀
    | some n => seq S n.1
  have hfib : ∀ sp : Spec S, Nonempty ({x : Option {n : ℕ // N ≤ n} // f x = sp} ≃ {n : ℕ // seq S n = sp}) := by
    intro sp
    have hinf_nat : Infinite {n : ℕ // seq S n = sp} := infinite_fiber_seq S sp
    have hinf_opt : Infinite {x : Option {n : ℕ // N ≤ n} // f x = sp} := by
      rcases surjSpec_surjective S sp with ⟨a, ha⟩
      refine Infinite.of_injective
        (fun b : ℕ =>
          let m := Nat.pair a (b + N)
          have hm : N ≤ m := le_trans (Nat.le_add_left N b) (Nat.right_le_pair a (b + N))
          ⟨some ⟨m, hm⟩, by simp [f, m, seq, ha]⟩) ?_
      intro b₁ b₂ h
      have hval : Nat.pair a (b₁ + N) = Nat.pair a (b₂ + N) := by
        have := congrArg (fun z : {x : Option {n : ℕ // N ≤ n} // f x = sp} => z.1) h
        simpa using this
      have := congrArg (fun k => (Nat.unpair k).2) hval
      simp at this
      omega
    have h1 : Cardinal.mk {x : Option {n : ℕ // N ≤ n} // f x = sp} = Cardinal.aleph0 :=
      Cardinal.mk_eq_aleph0 _
    have h2 : Cardinal.mk {n : ℕ // seq S n = sp} = Cardinal.aleph0 :=
      Cardinal.mk_eq_aleph0 _
    exact Cardinal.eq.mp (h1.trans h2.symm)
  let e : Option {n : ℕ // N ≤ n} ≃ ℕ :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight (fun sp => (hfib sp).some)).trans
        (Equiv.sigmaFiberEquiv (seq S)))
  have he_spec : ∀ x : Option {n : ℕ // N ≤ n}, seq S (e x) = f x := by
    intro x
    exact ((hfib (f x)).some ⟨x, rfl⟩).2
  exact ⟨e, he_spec none, fun n => he_spec (some n)⟩

theorem interval_isomorphic_L (S : Set ℕ) (A B : L S) (hAB : A < B) :
    Nonempty (L S ≃o Set.Icc A B) := by
  rcases A.supp with ⟨N₁, hN₁⟩
  rcases B.supp with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hA : ∀ x y : X S, (∀ i < N, x i = y i) → (x ∈ A.carrier ↔ y ∈ A.carrier) :=
    fun x y h => hN₁ x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
  have hB : ∀ x y : X S, (∀ i < N, x i = y i) → (x ∈ B.carrier ↔ y ∈ B.carrier) :=
    fun x y h => hN₂ x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
  let base : X S := fun n => Classical.arbitrary (seq S n).Carrier
  let extN : L.Pref S N → X S := fun u n => if h : n < N then u ⟨n, h⟩ else base n
  let C₀ : Set (L.Pref S N) := {u | extN u ∈ B.carrier ∧ extN u ∉ A.carrier}
  have hAB_sub : A.carrier ⊆ B.carrier := le_of_lt hAB
  have hC₀_ne : C₀.Nonempty := by
    have hnot : ¬ (B.carrier ⊆ A.carrier) := fun h => ne_of_lt hAB (L.ext (Set.Subset.antisymm hAB_sub h))
    rcases Set.not_subset.mp hnot with ⟨x, hxB, hxA⟩
    refine ⟨fun i => x i.1, ?_⟩
    have hagree : ∀ i < N, extN (fun j => x j.1) i = x i := fun i hi => by simp [extN, hi]
    exact ⟨(hB _ _ hagree).mpr hxB, fun h => hxA ((hA _ _ hagree).mp h)⟩
  have hC₀_conv : ∀ u ∈ C₀, ∀ w ∈ C₀, ∀ v, u ≤ v → v ≤ w → v ∈ C₀ := by
    intro u hu w hw v huv hvw
    have h1 : extN u ≤ extN v := fun n => by
      by_cases h : n < N
      · simp only [extN, h, ↓reduceDIte]; exact huv ⟨n, h⟩
      · simp [extN, h]
    have h2 : extN v ≤ extN w := fun n => by
      by_cases h : n < N
      · simp only [extN, h, ↓reduceDIte]; exact hvw ⟨n, h⟩
      · simp [extN, h]
    exact ⟨B.upper _ _ h1 hu.1, fun hvA => hw.2 (A.upper _ _ h2 hvA)⟩
  let pp := prodPrefix (S := S) N
  let D : Set pp.1.Carrier := {p | pp.2.symm p ∈ C₀}
  have hD_ne : D.Nonempty := by
    rcases hC₀_ne with ⟨u, hu⟩
    exact ⟨pp.2 u, by simp [D, hu]⟩
  have hD_conv : ∀ x ∈ D, ∀ z ∈ D, ∀ y, x ≤ y → y ≤ z → y ∈ D := by
    intro x hx z hz y hxy hyz
    exact hC₀_conv _ hx _ hz _ (pp.2.symm.le_iff_le.mpr hxy) (pp.2.symm.le_iff_le.mpr hyz)
  let sp₀ : Spec S := Spec.subConvex pp.1 D hD_ne hD_conv
  let subEq := Spec.subConvexEquiv pp.1 D hD_ne hD_conv
  let eC₀ : C₀ ≃o sp₀.Carrier :=
    { toFun := fun u => subEq ⟨pp.2 u.1, by simp [D, u.2]⟩
      invFun := fun p =>
        let q := subEq.symm p
        ⟨pp.2.symm q.1, q.2⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun p => by simp
      map_rel_iff' := fun {u v} => by
        change subEq ⟨pp.2 u.1, _⟩ ≤ subEq ⟨pp.2 v.1, _⟩ ↔ u ≤ v
        rw [subEq.le_iff_le]
        exact pp.2.le_iff_le }
  rcases exists_reindexing N sp₀ with ⟨σ, hσ0, hσs⟩
  have hmem_iff : ∀ x : X S, (x ∈ B.carrier ∧ x ∉ A.carrier) ↔ (fun i : Fin N => x i.1) ∈ C₀ := by
    intro x
    have hagree : ∀ i < N, extN (fun j => x j.1) i = x i := fun i hi => by simp [extN, hi]
    simp [C₀, hB _ _ hagree, hA _ _ hagree]
  let toX : {x : X S // x ∈ B.carrier ∧ x ∉ A.carrier} → X S := fun x j =>
    match h : σ.symm j with
    | none =>
      have hj : sp₀ = seq S j := by
        have h1 : j = σ none := (Equiv.symm_apply_eq σ).mp h
        rw [h1, hσ0]
      cast (congrArg Spec.Carrier hj) (eC₀ ⟨fun i => x.1 i.1, (hmem_iff x.1).mp x.2⟩)
    | some n =>
      have hj : seq S n.1 = seq S j := by
        have h1 : j = σ (some n) := (Equiv.symm_apply_eq σ).mp h
        rw [h1, hσs n]
      cast (congrArg Spec.Carrier hj) (x.1 n.1)
  let fromX : X S → {x : X S // x ∈ B.carrier ∧ x ∉ A.carrier} := fun y =>
    let u : C₀ := eC₀.symm (cast (congrArg Spec.Carrier hσ0) (y (σ none)))
    let x : X S := fun i =>
      if h : i < N then u.1 ⟨i, h⟩
      else cast (congrArg Spec.Carrier (hσs ⟨i, Nat.le_of_not_lt h⟩)) (y (σ (some ⟨i, Nat.le_of_not_lt h⟩)))
    have hx_pref : (fun i : Fin N => x i.1) = u.1 := funext fun i => by simp [x, i.2]
    ⟨x, (hmem_iff x).mpr (by rw [hx_pref]; exact u.2)⟩
  have hleft : ∀ x, fromX (toX x) = x := by
    intro x
    apply Subtype.ext
    funext i
    by_cases hi : i < N
    · simp only [fromX, hi, ↓reduceDIte]
      have h0 : toX x (σ none) = cast (congrArg Spec.Carrier hσ0.symm)
          (eC₀ ⟨fun j => x.1 j.1, (hmem_iff x.1).mp x.2⟩) := by
        simp only [toX]
        split
        · rfl
        · rename_i n heq; simp at heq
      rw [h0, cast_cast, cast_eq, eC₀.symm_apply_apply]
    · simp only [fromX, hi, ↓reduceDIte]
      let n : {n : ℕ // N ≤ n} := ⟨i, Nat.le_of_not_lt hi⟩
      have h1 : toX x (σ (some n)) = cast (congrArg Spec.Carrier (hσs n).symm) (x.1 i) := by
        simp only [toX]
        split
        · rename_i heq; simp at heq
        · rename_i n' heq
          have hn' : n' = n := (by simpa using heq : n = n').symm
          subst hn'
          rfl
      rw [h1, cast_cast, cast_eq]
  have hright : ∀ y, toX (fromX y) = y := by
    intro y
    funext j
    simp only [toX]
    split
    · rename_i heq
      have hj : j = σ none := (Equiv.symm_apply_eq σ).mp heq
      have hpref : (⟨fun i => (fromX y).1 i.1, (hmem_iff (fromX y).1).mp (fromX y).2⟩ : C₀) =
          eC₀.symm (cast (congrArg Spec.Carrier hσ0) (y (σ none))) := by
        apply Subtype.ext; funext i; simp [fromX, i.2]
      rw [hpref, eC₀.apply_symm_apply, cast_cast]
      subst hj; rfl
    · rename_i n heq
      have hj : j = σ (some n) := (Equiv.symm_apply_eq σ).mp heq
      have hnot : ¬ (n.1 < N) := Nat.not_lt.mpr n.2
      simp only [fromX, hnot, ↓reduceDIte, cast_cast]
      subst hj; rfl
  have hle_toX : ∀ x₁ x₂, x₁ ≤ x₂ → toX x₁ ≤ toX x₂ := by
    intro x₁ x₂ hle j
    simp only [toX]
    split
    · rename_i heq
      have hj : sp₀ = seq S j := by rw [(Equiv.symm_apply_eq σ).mp heq, hσ0]
      have hsub : (⟨fun i => x₁.1 i.1, (hmem_iff x₁.1).mp x₁.2⟩ : C₀) ≤
          ⟨fun i => x₂.1 i.1, (hmem_iff x₂.1).mp x₂.2⟩ := fun i => hle i.1
      exact (Spec.cast_carrier_le_iff hj).mpr (eC₀.le_iff_le.mpr hsub)
    · rename_i n heq
      have hj : seq S n.1 = seq S j := by rw [(Equiv.symm_apply_eq σ).mp heq, hσs n]
      exact (Spec.cast_carrier_le_iff hj).mpr (hle n.1)
  have hle_fromX : ∀ y₁ y₂, y₁ ≤ y₂ → fromX y₁ ≤ fromX y₂ := by
    intro y₁ y₂ hle i
    by_cases hi : i < N
    · simp only [fromX, hi, ↓reduceDIte]
      have h0 := (Spec.cast_carrier_le_iff hσ0).mpr (hle (σ none))
      exact (eC₀.symm.le_iff_le.mpr h0) ⟨i, hi⟩
    · simp only [fromX, hi, ↓reduceDIte]
      let n : {n : ℕ // N ≤ n} := ⟨i, Nat.le_of_not_lt hi⟩
      exact (Spec.cast_carrier_le_iff (hσs n)).mpr (hle (σ (some n)))
  have hsupp_toX : ∀ M : ℕ, ∃ M' : ℕ, ∀ x₁ x₂ : {x : X S // x ∈ B.carrier ∧ x ∉ A.carrier},
      (∀ i < M', x₁.1 i = x₂.1 i) → ∀ j < M, toX x₁ j = toX x₂ j := by
    intro M
    let bound : Fin M → ℕ := fun j =>
      match σ.symm j.1 with
      | none => N
      | some n => n.1 + 1
    let M' := max N ((Finset.univ : Finset (Fin M)).sup bound)
    refine ⟨M', fun x₁ x₂ hagree j hj => ?_⟩
    simp only [toX]
    split
    · have hpref : (⟨fun i => x₁.1 i.1, (hmem_iff x₁.1).mp x₁.2⟩ : C₀) =
          ⟨fun i => x₂.1 i.1, (hmem_iff x₂.1).mp x₂.2⟩ :=
        Subtype.ext (funext fun i => hagree i.1 (lt_of_lt_of_le i.2 (le_max_left _ _)))
      rw [hpref]
    · rename_i n heq
      have hlt : n.1 < M' := by
        have hle1 : bound ⟨j, hj⟩ ≤ (Finset.univ : Finset (Fin M)).sup bound :=
          Finset.le_sup (Finset.mem_univ (⟨j, hj⟩ : Fin M))
        have hb : bound ⟨j, hj⟩ = n.1 + 1 := by simp [bound, heq]
        omega
      rw [hagree n.1 hlt]
  have hsupp_fromX : ∀ M : ℕ, ∃ M' : ℕ, ∀ y₁ y₂ : X S,
      (∀ j < M', y₁ j = y₂ j) → ∀ i < M, (fromX y₁).1 i = (fromX y₂).1 i := by
    intro M
    let bound : Fin M → ℕ := fun i =>
      if h : i.1 < N then σ none + 1
      else σ (some ⟨i.1, Nat.le_of_not_lt h⟩) + 1
    let M' := (Finset.univ : Finset (Fin M)).sup bound
    refine ⟨M', fun y₁ y₂ hagree i hi => ?_⟩
    have hle1 : bound ⟨i, hi⟩ ≤ M' := Finset.le_sup (Finset.mem_univ (⟨i, hi⟩ : Fin M))
    by_cases hN : i < N
    · simp only [fromX, hN, ↓reduceDIte]
      have hlt : σ none < M' := by simp [bound, hN] at hle1; omega
      rw [hagree (σ none) hlt]
    · simp only [fromX, hN, ↓reduceDIte]
      have hlt : σ (some ⟨i, Nat.le_of_not_lt hN⟩) < M' := by simp [bound, hN] at hle1; omega
      rw [hagree _ hlt]
  let fwd : L S → Set.Icc A B := fun U =>
    ⟨{ carrier := A.carrier ∪ {x : X S | ∃ hx : x ∈ B.carrier ∧ x ∉ A.carrier, toX ⟨x, hx⟩ ∈ U.carrier}
       upper := by
         intro x y hxy hx
         rcases hx with hxA | ⟨hxBA, hxU⟩
         · exact Or.inl (A.upper x y hxy hxA)
         · by_cases hyA : y ∈ A.carrier
           · exact Or.inl hyA
           · have hyB : y ∈ B.carrier := B.upper x y hxy hxBA.1
             exact Or.inr ⟨⟨hyB, hyA⟩, U.upper _ _ (hle_toX ⟨x, hxBA⟩ ⟨y, hyB, hyA⟩ hxy) hxU⟩
       supp := by
         rcases U.supp with ⟨M, hM⟩
         rcases hsupp_toX M with ⟨M', hM'⟩
         refine ⟨max N M', fun x y hxy => ?_⟩
         have hNxy : ∀ i < N, x i = y i := fun i hi => hxy i (lt_of_lt_of_le hi (le_max_left _ _))
         have hMxy : ∀ i < M', x i = y i := fun i hi => hxy i (lt_of_lt_of_le hi (le_max_right _ _))
         have hAx := hA x y hNxy
         have hBx := hB x y hNxy
         constructor
         · rintro (hxA | ⟨hxBA, hxU⟩)
           · exact Or.inl (hAx.mp hxA)
           · have hyBA : y ∈ B.carrier ∧ y ∉ A.carrier := ⟨hBx.mp hxBA.1, fun h => hxBA.2 (hAx.mpr h)⟩
             exact Or.inr ⟨hyBA, (hM _ _ (hM' ⟨x, hxBA⟩ ⟨y, hyBA⟩ hMxy)).mp hxU⟩
         · rintro (hyA | ⟨hyBA, hyU⟩)
           · exact Or.inl (hAx.mpr hyA)
           · have hxBA : x ∈ B.carrier ∧ x ∉ A.carrier := ⟨hBx.mpr hyBA.1, fun h => hyBA.2 (hAx.mp h)⟩
             exact Or.inr ⟨hxBA, (hM _ _ (hM' ⟨x, hxBA⟩ ⟨y, hyBA⟩ hMxy)).mpr hyU⟩ },
     ⟨fun _ hx => Or.inl hx, fun _ hx => hx.elim (fun h => hAB_sub h) (fun h => h.1.1)⟩⟩
  let bwd : Set.Icc A B → L S := fun V =>
    { carrier := {y : X S | (fromX y).1 ∈ V.1.carrier}
      upper := fun y₁ y₂ hle hy => V.1.upper _ _ (hle_fromX y₁ y₂ hle) hy
      supp := by
        rcases V.1.supp with ⟨M, hM⟩
        rcases hsupp_fromX M with ⟨M', hM'⟩
        exact ⟨M', fun y₁ y₂ hxy => hM _ _ (hM' y₁ y₂ hxy)⟩ }
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun U => by
      apply L.ext; ext y
      change (fromX y).1 ∈ (fwd U).1.carrier ↔ y ∈ U.carrier
      simp only [fwd, Set.mem_union]
      constructor
      · rintro (hA_in | ⟨hxBA, hxU⟩)
        · exact ((fromX y).2.2 hA_in).elim
        · rwa [hright y] at hxU
      · intro hyU
        exact Or.inr ⟨(fromX y).2, by rwa [hright y]⟩
    right_inv := fun V => by
      apply Subtype.ext; apply L.ext; ext x
      simp only [fwd, bwd, Set.mem_union]
      constructor
      · rintro (hxA | ⟨hxBA, hxV⟩)
        · exact V.2.1 hxA
        · have : (fromX (toX ⟨x, hxBA⟩)).1 ∈ V.1.carrier := hxV
          rwa [hleft ⟨x, hxBA⟩] at this
      · intro hxV
        by_cases hxA : x ∈ A.carrier
        · exact Or.inl hxA
        · have hxBA : x ∈ B.carrier ∧ x ∉ A.carrier := ⟨V.2.2 hxV, hxA⟩
          exact Or.inr ⟨hxBA, by change (fromX (toX ⟨x, hxBA⟩)).1 ∈ V.1.carrier; rwa [hleft ⟨x, hxBA⟩]⟩
    map_rel_iff' := fun {U₁ U₂} => by
      change (fwd U₁).1.carrier ⊆ (fwd U₂).1.carrier ↔ U₁.carrier ⊆ U₂.carrier
      constructor
      · intro h y hy
        have h1 : (fromX y).1 ∈ (fwd U₁).1.carrier :=
          Or.inr ⟨(fromX y).2, by rwa [hright y]⟩
        have h2 : (fromX y).1 ∈ (fwd U₂).1.carrier := h h1
        rcases h2 with hA_in | h2'
        · exact ((fromX y).2.2 hA_in).elim
        · rcases h2' with ⟨hxBA, hU2⟩
          have hsub : (⟨(fromX y).1, hxBA⟩ : {x : X S // x ∈ B.carrier ∧ x ∉ A.carrier}) = fromX y :=
            Subtype.ext rfl
          rw [hsub, hright y] at hU2
          exact hU2
      · intro h x hx
        rcases hx with hxA | ⟨hxBA, hxU₁⟩
        · exact Or.inl hxA
        · exact Or.inr ⟨hxBA, h hxU₁⟩ }⟩

/-! ### 6. Prime filters of a lattice and `X S ≃o PrimeFilter (L S)` -/

structure PrimeFilter (α : Type*) [Lattice α] : Type _ where
  carrier : Set α
  nonempty : carrier.Nonempty
  proper : ∃ a, a ∉ carrier
  upper : ∀ a b, a ≤ b → a ∈ carrier → b ∈ carrier
  inf_mem : ∀ a b, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  prime : ∀ a b, a ⊔ b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

namespace PrimeFilter

lemma ext {α : Type*} [Lattice α] {F G : PrimeFilter α} (h : F.carrier = G.carrier) : F = G := by
  cases F; cases G; simp_all

instance instPartialOrder (α : Type*) [Lattice α] : PartialOrder (PrimeFilter α) where
  le F G := F.carrier ⊆ G.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm F G h1 h2 := by
    cases F; cases G; congr; exact Set.Subset.antisymm h1 h2

def mapOrderIso {α β : Type*} [Lattice α] [Lattice β] (e : α ≃o β) :
    PrimeFilter α ≃o PrimeFilter β where
  toFun F :=
    { carrier := e '' F.carrier
      nonempty := F.nonempty.image e
      proper := let ⟨a, ha⟩ := F.proper; ⟨e a, fun ⟨a', ha', heq⟩ => ha (e.injective heq ▸ ha')⟩
      upper := fun b₁ b₂ hle ⟨a₁, ha₁, heq⟩ =>
        ⟨e.symm b₂, F.upper a₁ (e.symm b₂) (by rw [← heq] at hle; simpa using e.symm.le_iff_le.mpr hle) ha₁,
          e.apply_symm_apply b₂⟩
      inf_mem := fun b₁ b₂ ⟨a₁, ha₁, h1⟩ ⟨a₂, ha₂, h2⟩ =>
        ⟨a₁ ⊓ a₂, F.inf_mem a₁ a₂ ha₁ ha₂, by rw [map_inf, h1, h2]⟩
      prime := fun b₁ b₂ ⟨a, ha, heq⟩ => by
        have hsup : a = e.symm b₁ ⊔ e.symm b₂ := by
          apply e.injective
          rw [map_sup, e.apply_symm_apply, e.apply_symm_apply, heq]
        rw [hsup] at ha
        rcases F.prime _ _ ha with h1 | h2
        · exact Or.inl ⟨e.symm b₁, h1, e.apply_symm_apply b₁⟩
        · exact Or.inr ⟨e.symm b₂, h2, e.apply_symm_apply b₂⟩ }
  invFun G :=
    { carrier := e.symm '' G.carrier
      nonempty := G.nonempty.image e.symm
      proper := let ⟨b, hb⟩ := G.proper; ⟨e.symm b, fun ⟨b', hb', heq⟩ => hb (e.symm.injective heq ▸ hb')⟩
      upper := fun a₁ a₂ hle ⟨b₁, hb₁, heq⟩ =>
        ⟨e a₂, G.upper b₁ (e a₂) (by rw [← heq] at hle; simpa using e.le_iff_le.mpr hle) hb₁,
          e.symm_apply_apply a₂⟩
      inf_mem := fun a₁ a₂ ⟨b₁, hb₁, h1⟩ ⟨b₂, hb₂, h2⟩ =>
        ⟨b₁ ⊓ b₂, G.inf_mem b₁ b₂ hb₁ hb₂, by rw [map_inf, h1, h2]⟩
      prime := fun a₁ a₂ ⟨b, hb, heq⟩ => by
        have hsup : b = e a₁ ⊔ e a₂ := by
          apply e.symm.injective
          rw [map_sup, e.symm_apply_apply, e.symm_apply_apply, heq]
        rw [hsup] at hb
        rcases G.prime _ _ hb with h1 | h2
        · exact Or.inl ⟨e a₁, h1, e.symm_apply_apply a₁⟩
        · exact Or.inr ⟨e a₂, h2, e.symm_apply_apply a₂⟩ }
  left_inv F := PrimeFilter.ext (by ext a; simp)
  right_inv G := PrimeFilter.ext (by ext b; simp)
  map_rel_iff' := fun {F₁ F₂} => by
    change e '' F₁.carrier ⊆ e '' F₂.carrier ↔ F₁.carrier ⊆ F₂.carrier
    constructor
    · intro h a ha
      rcases h ⟨a, ha, rfl⟩ with ⟨a', ha', heq⟩
      exact e.injective heq ▸ ha'
    · intro h b ⟨a, ha, heq⟩
      exact ⟨a, h ha, heq⟩

lemma bot_not_mem {S : Set ℕ} (F : PrimeFilter (L S)) : L.botElem S ∉ F.carrier := by
  intro hbot
  rcases F.proper with ⟨U, hU⟩
  exact hU (F.upper (L.botElem S) U (Set.empty_subset _) hbot)

lemma top_mem {S : Set ℕ} (F : PrimeFilter (L S)) : L.topElem S ∈ F.carrier := by
  rcases F.nonempty with ⟨U, hU⟩
  exact F.upper U (L.topElem S) (Set.subset_univ _) hU

def finInf {S : Set ℕ} {ι : Type*} (s : Finset ι) (g : ι → L S) : L S where
  carrier := ⋂ i ∈ s, (g i).carrier
  upper := fun x y hxy hx => by
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi; exact (g i).upper x y hxy (hx i hi)
  supp := finSupp_biInter s (fun i => (g i).carrier) (fun i _ => (g i).supp)

def finSup {S : Set ℕ} {ι : Type*} (s : Finset ι) (g : ι → L S) : L S where
  carrier := ⋃ i ∈ s, (g i).carrier
  upper := fun x y hxy hx => by
    simp only [Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨i, hi, hxi⟩
    exact ⟨i, hi, (g i).upper x y hxy hxi⟩
  supp := finSupp_biUnion s (fun i => (g i).carrier) (fun i _ => (g i).supp)

lemma finInf_mem {S : Set ℕ} (F : PrimeFilter (L S)) {ι : Type*}
    (s : Finset ι) (g : ι → L S) (h : ∀ i ∈ s, g i ∈ F.carrier) :
    finInf s g ∈ F.carrier := by
  induction s using Finset.induction with
  | empty =>
    have heq : finInf ∅ g = L.topElem S := L.ext (by ext x; simp [finInf, L.topElem])
    rw [heq]; exact top_mem F
  | @insert a t hat ih =>
    have h1 : g a ∈ F.carrier := h a (Finset.mem_insert_self a t)
    have h2 : finInf t g ∈ F.carrier := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have heq : finInf (insert a t) g = g a ⊓ finInf t g := by
      apply L.ext; ext x
      change (x ∈ ⋂ i ∈ insert a t, (g i).carrier) ↔ (x ∈ (g a).carrier ∧ x ∈ ⋂ i ∈ t, (g i).carrier)
      simp
    rw [heq]
    exact F.inf_mem _ _ h1 h2

lemma finSup_mem {S : Set ℕ} (F : PrimeFilter (L S)) {ι : Type*}
    (s : Finset ι) (g : ι → L S) (hmem : finSup s g ∈ F.carrier) :
    ∃ i ∈ s, g i ∈ F.carrier := by
  induction s using Finset.induction with
  | empty =>
    exfalso
    have heq : finSup ∅ g = L.botElem S := L.ext (by ext x; simp [finSup, L.botElem])
    rw [heq] at hmem
    exact bot_not_mem F hmem
  | @insert a t hat ih =>
    have heq : finSup (insert a t) g = g a ⊔ finSup t g := by
      apply L.ext; ext x
      change (x ∈ ⋃ i ∈ insert a t, (g i).carrier) ↔ (x ∈ (g a).carrier ∨ x ∈ ⋃ i ∈ t, (g i).carrier)
      simp
    rw [heq] at hmem
    rcases F.prime _ _ hmem with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · rcases ih ht with ⟨i, hi, hgi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hgi⟩

lemma exists_pref_point {S : Set ℕ} (F : PrimeFilter (L S)) (N : ℕ) :
    ∃ p : L.Pref S N, ∀ (B : Set (L.Pref S N)) (hB : ∀ u v, u ≤ v → u ∈ B → v ∈ B),
      L.lift N B hB ∈ F.carrier ↔ p ∈ B := by
  let IsUp (A : Finset (L.Pref S N)) : Prop := ∀ u v, u ≤ v → u ∈ A → v ∈ A
  let good : Finset (Finset (L.Pref S N)) :=
    Finset.univ.filter (fun A => ∃ hA : IsUp A, L.lift N (A : Set (L.Pref S N)) hA ∈ F.carrier)
  let g : Finset (L.Pref S N) → L S := fun A =>
    if h : ∃ hA : IsUp A, L.lift N (A : Set (L.Pref S N)) hA ∈ F.carrier then
      L.lift N (A : Set (L.Pref S N)) h.1
    else L.topElem S
  have hg_mem : ∀ A ∈ good, g A ∈ F.carrier := by
    intro A hA
    have hA' : ∃ hU : IsUp A, L.lift N (A : Set (L.Pref S N)) hU ∈ F.carrier :=
      (Finset.mem_filter.mp hA).2
    simp only [g, hA', ↓reduceDIte]
    exact hA'.2
  have hinf := finInf_mem F good g hg_mem
  let A₀ : Finset (L.Pref S N) := Finset.univ.filter (fun u => ∀ A ∈ good, u ∈ A)
  have hA₀_up : IsUp A₀ := by
    intro u v huv hu
    have hu' := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun A hA => ?_⟩
    have hA' := (Finset.mem_filter.mp hA).2
    exact hA'.1 u v huv (hu' A hA)
  have hA₀_eq : L.lift N (A₀ : Set (L.Pref S N)) hA₀_up = finInf good g := by
    apply L.ext; ext x
    change (fun i : Fin N => x i.1) ∈ A₀ ↔ x ∈ ⋂ A ∈ good, (g A).carrier
    simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter]
    constructor
    · intro hx A hA
      have hA' : ∃ hU : IsUp A, L.lift N (A : Set (L.Pref S N)) hU ∈ F.carrier :=
        (Finset.mem_filter.mp hA).2
      simp only [g, hA', ↓reduceDIte]
      exact hx A hA
    · intro hx A hA
      have hA' : ∃ hU : IsUp A, L.lift N (A : Set (L.Pref S N)) hU ∈ F.carrier :=
        (Finset.mem_filter.mp hA).2
      have hxA := hx A hA
      simp only [g, hA', ↓reduceDIte] at hxA
      exact hxA
  let upL : L.Pref S N → L S := fun a =>
    L.lift N {u | a ≤ u} (fun _ _ huv hau => le_trans hau huv)
  have hsup_eq : L.lift N (A₀ : Set (L.Pref S N)) hA₀_up = finSup A₀ upL := by
    apply L.ext; ext x
    change (fun i : Fin N => x i.1) ∈ A₀ ↔ x ∈ ⋃ a ∈ A₀, (upL a).carrier
    simp only [Set.mem_iUnion]
    constructor
    · intro hx; exact ⟨fun i => x i.1, hx, show (fun i : Fin N => x i.1) ≤ (fun i : Fin N => x i.1) from le_rfl⟩
    · rintro ⟨a, ha, hax⟩; exact hA₀_up a _ hax ha
  have hsup_mem : finSup A₀ upL ∈ F.carrier := by
    rw [← hsup_eq, hA₀_eq]; exact hinf
  rcases finSup_mem F A₀ upL hsup_mem with ⟨p, hpA₀, hp_mem⟩
  refine ⟨p, fun B hB => ?_⟩
  constructor
  · intro hBF
    let Bf : Finset (L.Pref S N) := Finset.univ.filter (fun u => u ∈ B)
    have hBf_up : IsUp Bf := fun u v huv hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hB u v huv (Finset.mem_filter.mp hu).2⟩
    have hBf_good : Bf ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ Bf, ⟨hBf_up, ?_⟩⟩
      have heq : L.lift N (Bf : Set (L.Pref S N)) hBf_up = L.lift N B hB := by
        apply L.ext; ext x; simp [L.lift, Bf]
      rw [heq]; exact hBF
    have hpBf := (Finset.mem_filter.mp hpA₀).2 Bf hBf_good
    exact (Finset.mem_filter.mp hpBf).2
  · intro hpB
    refine F.upper (upL p) (L.lift N B hB) ?_ hp_mem
    intro x hx
    exact hB p _ hx hpB

noncomputable def equivX (S : Set ℕ) : X S ≃o PrimeFilter (L S) := by
  let toPF : X S → PrimeFilter (L S) := fun x =>
    { carrier := {U | x ∈ U.carrier}
      nonempty := ⟨L.topElem S, Set.mem_univ x⟩
      proper := ⟨L.botElem S, fun h => h⟩
      upper := fun _ _ hUV hx => hUV hx
      inf_mem := fun _ _ hU hV => ⟨hU, hV⟩
      prime := fun _ _ hUV => hUV }
  have hord : ∀ x y : X S, toPF x ≤ toPF y ↔ x ≤ y := by
    intro x y
    constructor
    · intro h n
      let U : L S :=
        { carrier := {z : X S | x n ≤ z n}
          upper := fun _ _ hzw hz => le_trans hz (hzw n)
          supp := ⟨n + 1, fun z w hzw => by simp [hzw n (Nat.lt_succ_self n)]⟩ }
      exact h (show U ∈ (toPF x).carrier from show x n ≤ x n from le_rfl)
    · intro h U hxU
      exact U.upper x y h hxU
  have hsurj : Function.Surjective toPF := by
    intro F
    let pOf : (N : ℕ) → L.Pref S N := fun N => (exists_pref_point F N).choose
    have hpOf : ∀ (N : ℕ) (B : Set (L.Pref S N)) (hB : ∀ u v, u ≤ v → u ∈ B → v ∈ B),
        L.lift N B hB ∈ F.carrier ↔ pOf N ∈ B :=
      fun N => (exists_pref_point F N).choose_spec
    let x : X S := fun n => pOf (n + 1) ⟨n, Nat.lt_succ_self n⟩
    have hx_agree : ∀ (N : ℕ) (i : Fin N), pOf N i = x i.1 := by
      intro N i
      have hiff : ∀ q : (seq S i.1).Carrier, q ≤ pOf N i ↔ q ≤ x i.1 := by
        intro q
        let B₁ : Set (L.Pref S N) := {u | q ≤ u i}
        let B₂ : Set (L.Pref S (i.1 + 1)) := {v | q ≤ v ⟨i.1, Nat.lt_succ_self i.1⟩}
        have h1 := hpOf N B₁ (fun _ _ huv hqu => le_trans hqu (huv i))
        have h2 := hpOf (i.1 + 1) B₂ (fun _ _ huv hqu => le_trans hqu (huv ⟨i.1, Nat.lt_succ_self i.1⟩))
        have heq : L.lift N B₁ (fun _ _ huv hqu => le_trans hqu (huv i)) =
            L.lift (i.1 + 1) B₂ (fun _ _ huv hqu => le_trans hqu (huv ⟨i.1, Nat.lt_succ_self i.1⟩)) := by
          apply L.ext; ext z; simp [L.lift, B₁, B₂]
        change pOf N ∈ B₁ ↔ pOf (i.1 + 1) ∈ B₂
        rw [← h1, heq, h2]
      exact le_antisymm ((hiff (pOf N i)).mp le_rfl) ((hiff (x i.1)).mpr le_rfl)
    refine ⟨x, ?_⟩
    apply le_antisymm
    · intro U hxU
      rcases U.supp with ⟨N, hN⟩
      let base : X S := fun n => Classical.arbitrary (seq S n).Carrier
      let extN : L.Pref S N → X S := fun u n => if h : n < N then u ⟨n, h⟩ else base n
      let B : Set (L.Pref S N) := {u | extN u ∈ U.carrier}
      have hB : ∀ u v, u ≤ v → u ∈ B → v ∈ B := fun u v huv hu =>
        U.upper _ _ (fun n => by
          by_cases h : n < N
          · simp only [extN, h, ↓reduceDIte]; exact huv ⟨n, h⟩
          · simp [extN, h]) hu
      have hU_eq : U = L.lift N B hB := by
        apply L.ext; ext z
        exact (hN _ z (fun i hi => by simp [extN, hi])).symm
      rw [hU_eq, hpOf N B hB]
      have hp_eq : pOf N = fun i : Fin N => x i.1 := funext (hx_agree N)
      rw [hp_eq]
      exact (hN _ x (fun i hi => by simp [extN, hi])).mpr hxU
    · intro U hUF
      rcases U.supp with ⟨N, hN⟩
      let base : X S := fun n => Classical.arbitrary (seq S n).Carrier
      let extN : L.Pref S N → X S := fun u n => if h : n < N then u ⟨n, h⟩ else base n
      let B : Set (L.Pref S N) := {u | extN u ∈ U.carrier}
      have hB : ∀ u v, u ≤ v → u ∈ B → v ∈ B := fun u v huv hu =>
        U.upper _ _ (fun n => by
          by_cases h : n < N
          · simp only [extN, h, ↓reduceDIte]; exact huv ⟨n, h⟩
          · simp [extN, h]) hu
      have hU_eq : U = L.lift N B hB := by
        apply L.ext; ext z
        exact (hN _ z (fun i hi => by simp [extN, hi])).symm
      rw [hU_eq, hpOf N B hB] at hUF
      have hp_eq : pOf N = fun i : Fin N => x i.1 := funext (hx_agree N)
      rw [hp_eq] at hUF
      exact (hN _ x (fun i hi => by simp [extN, hi])).mp hUF
  have hinj : Function.Injective toPF := fun x y h =>
    le_antisymm ((hord x y).mp (le_of_eq h)) ((hord y x).mp (le_of_eq h.symm))
  exact
    { Equiv.ofBijective toPF ⟨hinj, hsurj⟩ with
      map_rel_iff' := fun {a b} => hord a b }

end PrimeFilter

/-! ### 7. Recovering `S` from `X S` via diamond intervals -/

lemma hasDiamond_X_iff (S : Set ℕ) (s : ℕ) :
    HasDiamond (X S) (s + 3) ↔ s ∈ S := by
  constructor
  · intro h
    rcases hasDiamond_pi_elim (by omega) h with ⟨n, hn⟩
    have hprod : HasDiamond (ProdPoset (seq S n).ks) (s + 3) :=
      hasDiamond_convex_elim (C := {x : ProdPoset (seq S n).ks | x ∈ (seq S n).C})
        (fun x hx z hz y hxy hyz => (seq S n).hconv x hx z hz y hxy hyz) hn
    rcases hasDiamond_pi_elim (by omega) hprod with ⟨i, hi⟩
    have heq : (seq S n).ks.get i = s + 3 := (hasDiamond_diamond_iff (by omega)).mp hi
    have hmem : (seq S n).ks.get i ∈ Allowed S := (seq S n).hks _ (List.get_mem _ _)
    rw [heq] at hmem
    rcases hmem with h0 | ⟨s', hs', hss⟩
    · omega
    · have : s' = s := by omega
      rwa [← this]
  · intro hs
    let sp : Spec S := Spec.singleSpec (s + 3) (Or.inr ⟨s, hs, rfl⟩)
    rcases surjSpec_surjective S sp with ⟨a, ha⟩
    let n := Nat.pair a 0
    have hn : seq S n = sp := by simp [n, seq, ha]
    have hsp : HasDiamond sp.Carrier (s + 3) :=
      HasDiamond.of_orderIso (Spec.singleSpecEquiv (s + 3) (Or.inr ⟨s, hs, rfl⟩)).symm
        ((hasDiamond_diamond_iff (by omega)).mpr rfl)
    have hn_diam : HasDiamond (seq S n).Carrier (s + 3) := by rw [hn]; exact hsp
    exact hasDiamond_pi_intro n hn_diam

/-! ### 8. Transporting `L S` to `Lattice ℕ` -/

noncomputable def equivNat (S : Set ℕ) : L S ≃ ℕ := by
  haveI : Countable (L S) := L.countable_L S
  haveI : Infinite (L S) := L.infinite_L S
  have h : Cardinal.mk (L S) = Cardinal.mk ℕ := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
  exact (Cardinal.eq.mp h).some

noncomputable def latticeNat (S : Set ℕ) : Lattice ℕ :=
  let e := equivNat S
  { le := fun a b => e.symm a ≤ e.symm b
    lt := fun a b => e.symm a < e.symm b
    le_refl := fun _ => le_refl _
    le_trans := fun _ _ _ => le_trans
    lt_iff_le_not_ge := fun _ _ => lt_iff_le_not_ge
    le_antisymm := fun _ _ h1 h2 => e.symm.injective (le_antisymm h1 h2)
    sup := fun a b => e (e.symm a ⊔ e.symm b)
    le_sup_left := fun _ _ => by simp [le_sup_left]
    le_sup_right := fun _ _ => by simp [le_sup_right]
    sup_le := fun _ _ _ h1 h2 => by simp [sup_le h1 h2]
    inf := fun a b => e (e.symm a ⊓ e.symm b)
    inf_le_left := fun _ _ => by simp [inf_le_left]
    inf_le_right := fun _ _ => by simp [inf_le_right]
    le_inf := fun _ _ _ h1 h2 => by simp [le_inf h1 h2] }

noncomputable def orderIsoNat (S : Set ℕ) :
    @OrderIso (L S) ℕ (L.instLattice S).toLE (latticeNat S).toLE :=
  { equivNat S with
    map_rel_iff' := fun {a b} => by
      change (equivNat S).symm (equivNat S a) ≤ (equivNat S).symm (equivNat S b) ↔ a ≤ b
      simp }

lemma interval_isomorphic_of_orderIso {α β : Type} [Lattice α] [Lattice β]
    (e : α ≃o β) (h : ∀ a b : α, a < b → Nonempty (α ≃o Set.Icc a b)) :
    OMA.S_mo_339700.IntervalIsomorphic β := by
  intro a b hab
  have hlt : e.symm a < e.symm b := e.symm.lt_iff_lt.mpr hab
  rcases h (e.symm a) (e.symm b) hlt with ⟨hIcc⟩
  let iccIso : Set.Icc (e.symm a) (e.symm b) ≃o Set.Icc a b :=
    { toFun := fun x => ⟨e x.1,
        by simpa using e.le_iff_le.mpr x.2.1,
        by simpa using e.le_iff_le.mpr x.2.2⟩
      invFun := fun y => ⟨e.symm y.1, e.symm.le_iff_le.mpr y.2.1, e.symm.le_iff_le.mpr y.2.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {_ _} => e.le_iff_le }
  exact ⟨e.symm.trans (hIcc.trans iccIso)⟩

lemma not_orderIso_latticeNat {s t : Set ℕ} (hst : s ≠ t) :
    IsEmpty (@OrderIso ℕ ℕ (latticeNat s).toLE (latticeNat t).toLE) := by
  refine ⟨fun eNat => ?_⟩
  let eL : L s ≃o L t :=
    @OrderIso.trans (L s) ℕ (L t) (L.instLattice s).toLE (latticeNat s).toLE (L.instLattice t).toLE
      (orderIsoNat s)
      (@OrderIso.trans ℕ ℕ (L t) (latticeNat s).toLE (latticeNat t).toLE (L.instLattice t).toLE
        eNat (@OrderIso.symm (L t) ℕ (L.instLattice t).toLE (latticeNat t).toLE (orderIsoNat t)))
  let ePF : PrimeFilter (L s) ≃o PrimeFilter (L t) := PrimeFilter.mapOrderIso eL
  let eX : X s ≃o X t :=
    (PrimeFilter.equivX s).trans (ePF.trans (PrimeFilter.equivX t).symm)
  apply hst
  ext k
  rw [← hasDiamond_X_iff s k, ← hasDiamond_X_iff t k]
  exact ⟨fun h => HasDiamond.of_orderIso eX h, fun h => HasDiamond.of_orderIso eX.symm h⟩

end Mo339700

theorem OMA.solution : type_of% @OMA.S_mo_339700.main :=
  ⟨Mo339700.latticeNat,
   fun s => @Mo339700.interval_isomorphic_of_orderIso (Mo339700.L s) ℕ
     (Mo339700.L.instLattice s) (Mo339700.latticeNat s)
     (Mo339700.orderIsoNat s) (Mo339700.interval_isomorphic_L s),
   fun _ _ hst => Mo339700.not_orderIso_latticeNat hst⟩
