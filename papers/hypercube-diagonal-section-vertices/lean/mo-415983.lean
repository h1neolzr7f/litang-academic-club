import OMAStatements.S_mo_415983

-- Problem: Vertices of a diagonal section of a hypercube (MathOverflow 415983)
-- Credit: @h1neolzr7f

namespace OMA.Mo415983Proof

open scoped BigOperators
open OMA.S_mo_415983

private lemma extreme_tight_kernel_trivial {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))) :
    let T : Finset (Fin n) := Finset.univ.filter (fun i => x i = 0 ∨ x i = 1)
    ∀ v ∈ V, (∀ i ∈ T, v i = 0) → v = 0 := by
  classical
  intro T v hv hvan
  by_contra hv0
  have hxP : x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) := hx.1
  have hx0 : ∀ i, 0 ≤ x i := hxP.1.1
  have hx1 : ∀ i, x i ≤ 1 := hxP.1.2
  have hxV : x ∈ V := hxP.2
  -- Find a positive step δ so x ± δ • v stays in [0, 1]^n
  let U : Finset (Fin n) := Finset.univ.filter (fun i => i ∉ T)
  have hU_nonempty : U.Nonempty := by
    by_contra hU
    rw [Finset.not_nonempty_iff_eq_empty] at hU
    apply hv0
    ext i
    have hi : i ∈ T := by
      by_contra hiT
      have : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, hiT⟩
      rw [hU] at this
      exact Finset.notMem_empty i this
    exact hvan i hi
  let step : Fin n → ℝ := fun i => min (x i) (1 - x i) / (|v i| + 1)
  have hstep_pos : ∀ i ∈ U, 0 < step i := by
    intro i hi
    have hiT : i ∉ T := (Finset.mem_filter.1 hi).2
    have hne : ¬ (x i = 0 ∨ x i = 1) := by
      simpa [T] using hiT
    push Not at hne
    have hxi0 : 0 < x i := lt_of_le_of_ne (hx0 i) (Ne.symm hne.1)
    have hxi1 : 0 < 1 - x i := sub_pos.2 (lt_of_le_of_ne (hx1 i) hne.2)
    have hden : 0 < |v i| + 1 := by positivity
    exact div_pos (lt_min hxi0 hxi1) hden
  set δ : ℝ := U.inf' hU_nonempty step
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hU_nonempty).2 hstep_pos
  have hδ_le : ∀ i ∈ U, δ ≤ step i := fun i hi => Finset.inf'_le step hi
  have hbound : ∀ i : Fin n, 0 ≤ (x + δ • v) i ∧ (x + δ • v) i ≤ 1 ∧
      0 ≤ (x - δ • v) i ∧ (x - δ • v) i ≤ 1 := by
    intro i
    by_cases hiT : i ∈ T
    · have hvi : v i = 0 := hvan i hiT
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi, mul_zero,
        add_zero, sub_zero]
      exact ⟨hx0 i, hx1 i, hx0 i, hx1 i⟩
    · have hiU : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, hiT⟩
      have hle : δ ≤ min (x i) (1 - x i) / (|v i| + 1) := hδ_le i hiU
      have hden : 0 < |v i| + 1 := by positivity
      have hmul : δ * (|v i| + 1) ≤ min (x i) (1 - x i) := (le_div_iff₀ hden).1 hle
      have habs : |δ * v i| ≤ min (x i) (1 - x i) := by
        rw [abs_mul, abs_of_pos hδ_pos]
        nlinarith [abs_nonneg (v i)]
      have h1 : |δ * v i| ≤ x i := le_trans habs (min_le_left _ _)
      have h2 : |δ * v i| ≤ 1 - x i := le_trans habs (min_le_right _ _)
      have h1' := abs_le.1 h1
      have h2' := abs_le.1 h2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hyP : x + δ • v ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => (hbound i).1, fun i => (hbound i).2.1⟩, V.add_mem hxV (V.smul_mem δ hv)⟩
  have hzP : x - δ • v ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => (hbound i).2.2.1, fun i => (hbound i).2.2.2⟩, V.sub_mem hxV (V.smul_mem δ hv)⟩
  have hseg : x ∈ openSegment ℝ (x + δ • v) (x - δ • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hxy : x + δ • v = x := hx.2 hyP hzP hseg
  have hδv : δ • v = 0 := by
    have := congrArg (fun u => u - x) hxy
    simpa using this
  rcases smul_eq_zero.1 hδv with hδ0 | hv0'
  · exact hδ_pos.ne' hδ0
  · exact hv0 hv0'

private lemma exists_subset_card_finrank_trivial_ker {n m : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (hdim : Module.finrank ℝ V = m) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      (∀ v ∈ V, (∀ i ∈ S, v i = 0) → v = 0) →
      ∃ I : Finset (Fin n), I ⊆ S ∧ I.card = m ∧ (∀ v ∈ V, (∀ i ∈ I, v i = 0) → v = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hScard hker
    -- First show m ≤ S.card via injectivity of restriction V → (S → ℝ)
    let res : V →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun v i => v.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_inj : Function.Injective res := by
      intro u w huw
      apply Subtype.ext
      have hdiff : u.1 - w.1 = 0 := by
        refine hker (u.1 - w.1) (V.sub_mem u.2 w.2) fun i hi => ?_
        have h := congrFun huw ⟨i, hi⟩
        simp only [res, LinearMap.coe_mk, AddHom.coe_mk] at h
        simp [h]
      exact sub_eq_zero.1 hdiff
    have hm_le : m ≤ S.card := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hres_inj
      rw [hdim, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
        Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_coe] at h1
      exact h1
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · exact ⟨S, Finset.Subset.refl S, hm_eq.symm, hker⟩
    · -- Since m < S.card, some j ∈ S is redundant
      have hex_red : ∃ j ∈ S, ∀ v ∈ V, (∀ i ∈ S.erase j, v i = 0) → v j = 0 := by
        by_contra hno
        push Not at hno
        choose f hfV hferase hfj using hno
        let fam : S → V := fun j => ⟨f j.1 j.2, hfV j.1 j.2⟩
        have hlin : LinearIndependent ℝ fam := by
          rw [Fintype.linearIndependent_iff]
          intro c hc j
          have hval : (∑ l : S, c l • fam l).1 j.1 = 0 := by
            rw [hc]; rfl
          have hsum : (∑ l : S, c l • fam l).1 j.1 = ∑ l : S, c l * f l.1 l.2 j.1 := by
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, fam]
          rw [hsum] at hval
          have hsingle : ∑ l : S, c l * f l.1 l.2 j.1 = c j * f j.1 j.2 j.1 := by
            refine Finset.sum_eq_single j (fun l _ hlj => ?_) (fun h => absurd (Finset.mem_univ j) h)
            have hne : j.1 ≠ l.1 := fun h => hlj (Subtype.ext h.symm)
            have hmem : j.1 ∈ S.erase l.1 := Finset.mem_erase.2 ⟨hne, j.2⟩
            rw [hferase l.1 l.2 j.1 hmem, mul_zero]
          rw [hsingle] at hval
          exact (mul_eq_zero.1 hval).resolve_right (hfj j.1 j.2)
        have hcard_le := hlin.fintype_card_le_finrank
        rw [Fintype.card_coe, hdim] at hcard_le
        omega
      rcases hex_red with ⟨j, hjS, hred⟩
      have hker' : ∀ v ∈ V, (∀ i ∈ S.erase j, v i = 0) → v = 0 := by
        intro v hv hvan
        refine hker v hv fun i hiS => ?_
        by_cases hij : i = j
        · subst hij; exact hred v hv hvan
        · exact hvan i (Finset.mem_erase.2 ⟨hij, hiS⟩)
      have hcard' : (S.erase j).card < k := by
        rw [Finset.card_erase_of_mem hjS, hScard]
        omega
      rcases ih (S.erase j).card hcard' (S.erase j) rfl hker' with ⟨I, hIsub, hIcard, hIker⟩
      exact ⟨I, Finset.Subset.trans hIsub (Finset.erase_subset j S), hIcard, hIker⟩

private lemma card_nonconst_bool (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card {b : I → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)} =
      2 ^ Fintype.card I - 2 := by
  classical
  let allF : Finset (I → Bool) := Finset.univ
  let good : Finset (I → Bool) := allF.filter (fun b => (∃ i, b i = true) ∧ (∃ i, b i = false))
  have hcard_sub : Fintype.card {b : I → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)} =
      good.card := by
    rw [Fintype.card_subtype]
  rw [hcard_sub]
  by_cases hI : Nonempty I
  · rcases hI with ⟨i0⟩
    have hconst_ne : (fun _ : I => true) ≠ (fun _ : I => false) := by
      intro h
      have := congrFun h i0
      simp at this
    have hgood_eq : good = allF \ {(fun _ : I => true), (fun _ : I => false)} := by
      ext b
      simp only [good, allF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩
        refine ⟨?_, ?_⟩
        · intro heq; have := congrFun heq i2; simp [h2] at this
        · intro heq; have := congrFun heq i1; simp [h1] at this
      · rintro ⟨hnt, hnf⟩
        constructor
        · by_contra h
          push Not at h
          apply hnf
          funext i
          cases hb : b i
          · rfl
          · exact absurd hb (h i)
        · by_contra h
          push Not at h
          apply hnt
          funext i
          cases hb : b i
          · exact absurd hb (h i)
          · rfl
    rw [hgood_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair hconst_ne]
    simp
  · have hzero : Fintype.card I = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hI)
    have hemp : good = ∅ := by
      ext b
      simp only [good, allF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨i, _⟩, _⟩
      exact hI ⟨i⟩
    rw [hemp, Finset.card_empty, hzero]
    norm_num

theorem main_proof :
    ∀ (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
      Module.finrank ℝ V = m → (1 : Fin n → ℝ) ∈ V →
      (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
        ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
  classical
  intro n m V hdim h1V
  set P : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ))
  set E : Set (Fin n → ℝ) := Set.extremePoints ℝ P
  set E' : Set (Fin n → ℝ) := E \ {(0 : Fin n → ℝ), (1 : Fin n → ℝ)}
  have hsub : E ⊆ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)) ∪ E' := by
    intro x hx
    by_cases h01 : x ∈ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ))
    · exact Or.inl h01
    · exact Or.inr ⟨hx, h01⟩
  -- Map E' injectively into Sigma type of (I, nonconst Bool assignment on I)
  let Target := Σ I : {I : Finset (Fin n) // I.card = m},
    {b : I.1 → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)}
  have hex_data : ∀ x : E',
      ∃ I : {I : Finset (Fin n) // I.card = m},
        (∀ i ∈ I.1, x.1 i = 0 ∨ x.1 i = 1) ∧
        (∀ v ∈ V, (∀ i ∈ I.1, v i = 0) → v = 0) := by
    intro x
    have hker := extreme_tight_kernel_trivial V x.2.1
    set T : Finset (Fin n) := Finset.univ.filter (fun i => x.1 i = 0 ∨ x.1 i = 1)
    rcases exists_subset_card_finrank_trivial_ker V hdim T.card T rfl hker with
      ⟨I, hIT, hIcard, hIker⟩
    refine ⟨⟨I, hIcard⟩, fun i hi => ?_, hIker⟩
    exact (Finset.mem_filter.1 (hIT hi)).2
  choose I_of hI_01 hI_ker using hex_data
  let mapE' : E' → Target := fun x =>
    ⟨I_of x, ⟨fun i => decide (x.1 i.1 = 1), by
      constructor
      · by_contra hall
        push Not at hall
        have hx0 : x.1 = 0 := by
          refine hI_ker x x.1 x.2.1.1.2 fun i hi => ?_
          have hne1 : x.1 i ≠ 1 := by
            have h := hall ⟨i, hi⟩
            simpa using h
          rcases hI_01 x i hi with h0 | h1
          · exact h0
          · exact absurd h1 hne1
        exact x.2.2 (Or.inl hx0)
      · by_contra hall
        push Not at hall
        have hx1 : x.1 = 1 := by
          have hdiff : x.1 - 1 = 0 := by
            refine hI_ker x (x.1 - 1) (V.sub_mem x.2.1.1.2 h1V) fun i hi => ?_
            have h := hall ⟨i, hi⟩
            have h1 : x.1 i = 1 := by
              cases hd : decide (x.1 i = 1)
              · exact absurd hd h
              · exact of_decide_eq_true hd
            simp [h1]
          exact sub_eq_zero.1 hdiff
        exact x.2.2 (Or.inr hx1)⟩⟩
  have hmap_inj : Function.Injective mapE' := by
    intro x y hxy
    have hIeq : (I_of x).1 = (I_of y).1 := congrArg (fun p : Target => p.1.1) hxy
    have haux : ∀ {I J : {I : Finset (Fin n) // I.card = m}}
        {fx : {b : I.1 → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)}}
        {fy : {b : J.1 → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)}},
        (⟨I, fx⟩ : Target) = ⟨J, fy⟩ →
        ∀ i (hi : i ∈ I.1) (hi' : i ∈ J.1), fx.1 ⟨i, hi⟩ = fy.1 ⟨i, hi'⟩ := by
      intro I J fx fy h i hi hi'
      cases h
      rfl
    apply Subtype.ext
    have hdiff : x.1 - y.1 = 0 := by
      refine hI_ker x (x.1 - y.1) (V.sub_mem x.2.1.1.2 y.2.1.1.2) fun i hi => ?_
      have hi' : i ∈ (I_of y).1 := hIeq ▸ hi
      have hdec : decide (x.1 i = 1) = decide (y.1 i = 1) := haux hxy i hi hi'
      rcases hI_01 x i hi with hx0 | hx1 <;> rcases hI_01 y i hi' with hy0 | hy1
      · simp [hx0, hy0]
      · simp [hx0, hy1] at hdec
      · simp [hx1, hy0] at hdec
      · simp [hx1, hy1]
    exact sub_eq_zero.1 hdiff
  have hTarget_card : Fintype.card Target = n.choose m * (2 ^ m - 2) := by
    simp only [Target, Fintype.card_sigma]
    have hinner : ∀ I : {I : Finset (Fin n) // I.card = m},
        Fintype.card {b : I.1 → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)} = 2 ^ m - 2 := by
      intro I
      rw [card_nonconst_bool, Fintype.card_coe, I.2]
    simp_rw [hinner]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    have hchoose : Fintype.card {I : Finset (Fin n) // I.card = m} = n.choose m := by
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter (fun I : Finset (Fin n) => I.card = m)) =
          (Finset.univ : Finset (Fin n)).powersetCard m := by
        ext I
        simp [Finset.mem_powersetCard]
      rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hchoose]
  have hE'_le : E'.encard ≤ (n.choose m * (2 ^ m - 2) : ℕ) := by
    have h1 : E'.encard = ENat.card E' := (ENat.card_coe_set_eq E').symm
    rw [h1, ← hTarget_card, ← ENat.card_eq_coe_fintype_card]
    exact ENat.card_le_card_of_injective hmap_inj
  have h01_le : ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard ≤ (2 : ℕ) := by
    calc ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard
        ≤ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard +
            ({(1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard := Set.encard_union_le _ _
      _ = 1 + 1 := by simp
      _ = (2 : ℕ) := by norm_num
  calc E.encard
      ≤ (({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)) ∪ E').encard :=
        Set.encard_le_encard hsub
    _ ≤ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard + E'.encard :=
        Set.encard_union_le _ _
    _ ≤ (2 : ℕ) + (n.choose m * (2 ^ m - 2) : ℕ) := add_le_add h01_le hE'_le
    _ = ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by push_cast; rfl

end OMA.Mo415983Proof

theorem OMA.solution : type_of% @OMA.S_mo_415983.main :=
  OMA.Mo415983Proof.main_proof
