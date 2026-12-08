import OMAStatements.S_mo_156682

open Matrix Finset

namespace Sub1Mo156682

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev G := Matrix.SpecialLinearGroup (Fin 5) F

private lemma G_ext {A B : G}
    (h : (A : Matrix (Fin 5) (Fin 5) F) = (B : Matrix (Fin 5) (Fin 5) F)) : A = B :=
  Matrix.SpecialLinearGroup.ext A B (fun i j => congrFun (congrFun h i) j)

private lemma mul_coe_inv (A : G) :
    (A : Matrix (Fin 5) (Fin 5) F) * ((A⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma inv_coe_mul (A : G) :
    ((A⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) * (A : Matrix (Fin 5) (Fin 5) F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma mulVec_e (M : Matrix (Fin 5) (Fin 5) F) (j i : Fin 5) :
    (M *ᵥ Pi.single j (1 : F)) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma mul_transvection_apply (M : Matrix (Fin 5) (Fin 5) F) (i j : Fin 5) (u : F) (a b : Fin 5) :
    (M * Matrix.transvection i j u) a b = M a b + if b = j then M a i * u else 0 := by
  rw [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hbj : b = j
  · subst hbj
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rw [Finset.sum_eq_zero]
    · simp [hbj]
    · intro k _; simp [Ne.symm hbj]

private def mkT (i j : Fin 5) (hij : i ≠ j) (c : F) : G :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩

private lemma coe_mkT (i j : Fin 5) (hij : i ≠ j) (c : F) :
    ((mkT i j hij c : G) : Matrix (Fin 5) (Fin 5) F) = Matrix.transvection i j c := rfl

private lemma mkT_inv (i j : Fin 5) (hij : i ≠ j) (c : F) :
    (mkT i j hij c)⁻¹ = mkT i j hij (-c) := by
  apply inv_eq_of_mul_eq_one_right
  apply G_ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, coe_mkT, coe_mkT]
  ext a b
  rw [mul_transvection_apply]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · subst haj; simp [hij, hij.symm]
    · simp [haj, Ne.symm haj]
  · by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · subst hbj; simp [hij, hij.symm]
      · simp [hab, hbj, Ne.symm hbj]
    · simp [hab, hai, Ne.symm hai]

private def diagPair (i j : Fin 5) (hij : i ≠ j) (c : F) (hc : c ≠ 0) : G :=
  ⟨Matrix.diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1), by
    rw [Matrix.det_diagonal]
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hji]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then c else if k = j then c⁻¹ else (1 : F)) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    simp [hij.symm, hrest, mul_inv_cancel₀ hc]⟩

private lemma coe_diagPair (i j : Fin 5) (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    ((diagPair i j hij c hc : G) : Matrix (Fin 5) (Fin 5) F) =
      Matrix.diagonal (fun k => if k = i then c else if k = j then c⁻¹ else 1) := rfl

private lemma diagPair_eq_transvections (i j : Fin 5) (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    diagPair i j hij c hc =
      mkT i j hij c * mkT j i hij.symm (-c⁻¹) * mkT i j hij c *
      (mkT i j hij (-1) * mkT j i hij.symm 1 * mkT i j hij (-1)) := by
  apply G_ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_diagPair, coe_mkT]
  have hW : ∀ (u : F), u ≠ 0 → ∀ (a b : Fin 5),
      (Matrix.transvection i j u * Matrix.transvection j i (-u⁻¹) * Matrix.transvection i j u) a b =
        if a = i ∧ b = j then u
        else if a = j ∧ b = i then -u⁻¹
        else if a = b ∧ a ≠ i ∧ a ≠ j then 1
        else 0 := by
    intro u hu a b
    rw [mul_transvection_apply, mul_transvection_apply, mul_transvection_apply]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hai : a = i
    · subst hai
      by_cases hbi : b = a
      · subst hbi; simp [hij, hij.symm, mul_inv_cancel₀ hu]
      · by_cases hbj : b = j
        · subst hbj; simp [hij, hij.symm, mul_inv_cancel₀ hu]
        · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm]
    · by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; simp [hij, hij.symm]
        · by_cases hbj : b = a
          · subst hbj; simp [hij, hij.symm, inv_mul_cancel₀ hu]
          · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm]
      · by_cases hba : b = a
        · subst hba
          simp [hai, haj, Ne.symm hai, Ne.symm haj]
        · by_cases hbi : b = i
          · subst hbi; simp [hai, haj, hba, Ne.symm hai, Ne.symm haj, hij, hij.symm]
          · by_cases hbj : b = j
            · subst hbj; simp [hai, haj, hba, Ne.symm hai, Ne.symm haj, hij, hij.symm]
            · simp [hai, haj, hba, Ne.symm hba, hbi, hbj, Ne.symm hai]
  ext a b
  set W := Matrix.transvection i j c * Matrix.transvection j i (-c⁻¹) * Matrix.transvection i j c
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [mul_transvection_apply, mul_transvection_apply, mul_transvection_apply,
    mul_transvection_apply, mul_transvection_apply, mul_transvection_apply,
    mul_transvection_apply]
  have hWc : ∀ x y : Fin 5, W x y =
      if x = i ∧ y = j then c
      else if x = j ∧ y = i then -c⁻¹
      else if x = y ∧ x ≠ i ∧ x ≠ j then 1
      else 0 := hW c hc
  simp only [hWc, Matrix.diagonal_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi; simp [hij, hij.symm]
    · by_cases hbj : b = j
      · subst hbj; simp [hij, hij.symm]
      · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi; simp [hij, hij.symm]
      · by_cases hbj : b = a
        · subst hbj; simp [hij, hij.symm]
        · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm]
    · by_cases hab : a = b
      · subst hab; simp [hai, haj, Ne.symm hai, Ne.symm haj]
      · simp [hai, haj, hab, Ne.symm hai, Ne.symm haj]

private lemma closure_transvections_eq_top (H : Subgroup G)
    (hT : ∀ (i j : Fin 5) (hij : i ≠ j) (c : F), mkT i j hij c ∈ H) :
    H = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let P : Matrix (Fin 5) (Fin 5) F → Prop := fun A => ∃ h : A.det = 1, (⟨A, h⟩ : G) ∈ H
  have hPM : P (M : Matrix (Fin 5) (Fin 5) F) := by
    apply Matrix.diagonal_transvection_induction P (M : Matrix (Fin 5) (Fin 5) F)
    · intro D hD
      rw [M.2] at hD
      have hprod : ∏ i : Fin 5, D i = 1 := by rwa [Matrix.det_diagonal] at hD
      have hne : ∀ i : Fin 5, D i ≠ 0 := by
        intro i hi
        have : ∏ k : Fin 5, D k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        rw [this] at hprod
        exact zero_ne_one hprod
      have hdp : ∀ (i : Fin 5) (hi : i ≠ 4), diagPair i 4 hi (D i) (hne i) ∈ H := by
        intro i hi
        rw [diagPair_eq_transvections]
        exact H.mul_mem
          (H.mul_mem (H.mul_mem (hT _ _ _ _) (hT _ _ _ _)) (hT _ _ _ _))
          (H.mul_mem (H.mul_mem (hT _ _ _ _) (hT _ _ _ _)) (hT _ _ _ _))
      have hD_eq : (⟨Matrix.diagonal D, hD⟩ : G) =
          diagPair 0 4 (by decide) (D 0) (hne 0) *
          diagPair 1 4 (by decide) (D 1) (hne 1) *
          diagPair 2 4 (by decide) (D 2) (hne 2) *
          diagPair 3 4 (by decide) (D 3) (hne 3) := by
        apply G_ext
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk,
          coe_diagPair, Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab
          fin_cases a
          · simp
          · simp
          · simp
          · simp
          · simp only [Matrix.diagonal_apply_eq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
            rw [Fin.prod_univ_five] at hprod
            have h0 := hne 0; have h1 := hne 1; have h2 := hne 2; have h3 := hne 3
            calc D 4 = (D 0)⁻¹ * (D 1)⁻¹ * (D 2)⁻¹ * (D 3)⁻¹ *
                  (D 0 * D 1 * D 2 * D 3 * D 4) := by field_simp [h0, h1, h2, h3]
              _ = (D 0)⁻¹ * (D 1)⁻¹ * (D 2)⁻¹ * (D 3)⁻¹ := by rw [hprod, mul_one]
        · simp [Matrix.diagonal_apply_ne _ hab]
      refine ⟨hD, ?_⟩
      rw [hD_eq]
      exact H.mul_mem (H.mul_mem (H.mul_mem (hdp 0 (by decide)) (hdp 1 (by decide)))
        (hdp 2 (by decide))) (hdp 3 (by decide))
    · intro t
      exact ⟨Matrix.det_transvection_of_ne t.i t.j t.hij t.c, hT t.i t.j t.hij t.c⟩
    · rintro A B ⟨hA, hAH⟩ ⟨hB, hBH⟩
      refine ⟨by rw [Matrix.det_mul, hA, hB, mul_one], ?_⟩
      exact H.mul_mem hAH hBH
  rcases hPM with ⟨_, hM⟩
  exact hM

private lemma all_transvections_of_T12 (N : Subgroup G) (hN : N.Normal)
    (h12 : mkT 1 2 (by decide) 1 ∈ N) :
    ∀ (i j : Fin 5) (hij : i ≠ j) (c : F), mkT i j hij c ∈ N := by
  have h12c : ∀ c : F, mkT 1 2 (by decide) c ∈ N := by
    intro c
    by_cases hc : c = 0
    · subst hc
      have : mkT 1 2 (by decide) 0 = 1 :=
        G_ext (by rw [coe_mkT, Matrix.SpecialLinearGroup.coe_one, Matrix.transvection_zero])
      rw [this]
      exact N.one_mem
    · let D := diagPair 1 0 (by decide) c hc
      have hcomm : D * mkT 1 2 (by decide) 1 = mkT 1 2 (by decide) c * D := by
        apply G_ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          coe_mkT, coe_mkT]
        dsimp [D]
        rw [coe_diagPair]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Matrix.transvection, Fin.sum_univ_five]
      have hconj : D * mkT 1 2 (by decide) 1 * D⁻¹ = mkT 1 2 (by decide) c := by
        rw [hcomm, mul_inv_cancel_right]
      rw [← hconj]
      exact hN.conj_mem _ h12 D
  intro i j hij c
  have hperm : ∃ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 ∧ σ 1 = i ∧ σ 2 = j := by
    have hex : ∃ σ : Equiv.Perm (Fin 5), σ 1 = i ∧ σ 2 = j := by
      let f : Equiv.Perm (Fin 5) := Equiv.swap 1 i
      let g : Equiv.Perm (Fin 5) := Equiv.swap (f 2) j
      refine ⟨g * f, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply]
        have hf1 : f 1 = i := Equiv.swap_apply_left 1 i
        rw [hf1]
        have hi2 : i ≠ f 2 := by
          intro h
          have : (1 : Fin 5) = 2 := f.injective (by rw [hf1, h])
          exact absurd this (by decide)
        exact Equiv.swap_apply_of_ne_of_ne hi2 hij
      · simp [Equiv.Perm.mul_apply, g]
    obtain ⟨σ, hσ1, hσ2⟩ := hex
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · exact ⟨σ, hpos, hσ1, hσ2⟩
    · refine ⟨σ * Equiv.swap (0 : Fin 5) 3, ?_, ?_, ?_⟩
      · rw [map_mul, Equiv.Perm.sign_swap (by decide), hneg]
        decide
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hσ1]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hσ2]
  obtain ⟨σ, hsign, hσ1, hσ2⟩ := hperm
  have hsign_inv : Equiv.Perm.sign σ⁻¹ = 1 := by rw [map_inv, hsign]; rfl
  let P : G := ⟨σ⁻¹.permMatrix F, by rw [Matrix.det_permutation, hsign_inv]; simp⟩
  have hcomm : P * mkT 1 2 (by decide) c = mkT i j hij c * P := by
    apply G_ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      coe_mkT, coe_mkT]
    dsimp [P]
    ext a b
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.add_apply]
    congr 1
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, Matrix.single_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    rw [Finset.sum_eq_single (1 : Fin 5)]
    · rw [Finset.sum_eq_single j]
      · have hinv1 : σ.symm a = 1 ↔ a = i := by
          rw [Equiv.symm_apply_eq, hσ1, eq_comm]
        have hinv2 : σ.symm j = 2 := by
          rw [Equiv.symm_apply_eq, hσ2]
        by_cases ha : a = i
        · subst ha
          have ha1 : σ.symm a = 1 := hinv1.mpr rfl
          by_cases hb : b = 2
          · subst hb; simp [ha1, hinv2]
          · simp [ha1, hinv2, Ne.symm hb]
        · have ha1 : σ.symm a ≠ 1 := fun h => ha (hinv1.mp h)
          simp [Ne.symm ha, ha1]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · intro k _ hk1; simp [Ne.symm hk1]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  have hconj : P * mkT 1 2 (by decide) c * P⁻¹ = mkT i j hij c := by
    rw [hcomm, mul_inv_cancel_right]
  rw [← hconj]
  exact hN.conj_mem _ (h12c c) P

private lemma exists_noncollinear_vec (A : Matrix (Fin 5) (Fin 5) F)
    (hns : ¬ ∃ c : F, A = c • (1 : Matrix (Fin 5) (Fin 5) F)) :
    ∃ v : Fin 5 → F, LinearIndependent F ![v, A *ᵥ v] := by
  by_contra hall
  push Not at hall
  have hcol : ∀ v : Fin 5 → F, ∃ c : F, A *ᵥ v = c • v := by
    intro v
    by_cases hv : v = 0
    · subst hv; exact ⟨0, by simp⟩
    · have hdep := hall v
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨g, hsum, k, hk⟩ := hdep
      rw [Fin.sum_univ_two] at hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      have hg1 : g 1 ≠ 0 := by
        intro h1
        rw [h1, zero_smul, add_zero] at hsum
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
        fin_cases k
        · exact hk hg0
        · exact hk h1
      refine ⟨-((g 1)⁻¹ * g 0), ?_⟩
      have h1 : g 1 • (A *ᵥ v) = -(g 0 • v) := eq_neg_of_add_eq_zero_right hsum
      calc A *ᵥ v = (g 1)⁻¹ • (g 1 • (A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
        _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
        _ = -((g 1)⁻¹ * g 0) • v := by rw [smul_neg, smul_smul, neg_smul]
  have he : ∀ i : Fin 5, ∃ c : F, A *ᵥ Pi.single i 1 = c • Pi.single i 1 :=
    fun i => hcol (Pi.single i 1)
  choose c hc using he
  have hceq : ∀ i : Fin 5, c i = c 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; rfl
    · obtain ⟨d, hd⟩ := hcol (Pi.single 0 1 + Pi.single i 1)
      rw [Matrix.mulVec_add, hc 0, hc i] at hd
      have h0 := congrFun hd 0
      have hi' := congrFun hd i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm hi), mul_one, mul_zero,
        add_zero, zero_add] at h0 hi'
      exact hi'.trans h0.symm
  apply hns
  refine ⟨c 0, ?_⟩
  ext i j
  have hcolj := congrFun (hc j) i
  rw [mulVec_e] at hcolj
  rw [hcolj, hceq j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Pi.single_eq_of_ne hij]

private lemma exists_SL_sending_e0_e1 (v w : Fin 5 → F)
    (hli : LinearIndependent F ![v, w]) :
    ∃ B : G, (B : Matrix (Fin 5) (Fin 5) F) *ᵥ Pi.single 0 1 = v ∧
      (B : Matrix (Fin 5) (Fin 5) F) *ᵥ Pi.single 1 1 = w := by
  let S : Set (Fin 5 → F) := Set.range ![v, w]
  have hv_ne_w : v ≠ w := by
    intro h
    have := hli.injective (show (![v, w] : Fin 2 → Fin 5 → F) 0 = ![v, w] 1 by simpa using h)
    exact absurd this (by decide)
  let eS : Fin 2 ≃ S := Equiv.ofBijective (fun i : Fin 2 => (⟨![v, w] i, ⟨i, rfl⟩⟩ : S))
    ⟨fun i j h => hli.injective (congrArg Subtype.val h),
     fun ⟨x, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  have hliS : LinearIndepOn F id S := by
    have hcomp : ((↑) : S → Fin 5 → F) = ![v, w] ∘ eS.symm := by
      funext s
      have hs : eS (eS.symm s) = s := eS.apply_symm_apply s
      exact (congrArg Subtype.val hs).symm
    change LinearIndependent F ((↑) : S → Fin 5 → F)
    rw [hcomp]
    exact hli.comp eS.symm eS.symm.injective
  let T : Set (Fin 5 → F) := hliS.extend (Set.subset_univ S)
  have hST : S ⊆ T := Module.Basis.subset_extend hliS
  let b : Module.Basis T F (Fin 5 → F) := Module.Basis.extend hliS
  have hcardT : Fintype.card T = 5 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let vT : T := ⟨v, hST ⟨0, rfl⟩⟩
  let wT : T := ⟨w, hST ⟨1, rfl⟩⟩
  have hvwT : vT ≠ wT := fun h => hv_ne_w (congrArg Subtype.val h)
  let rem : Finset T := (Finset.univ.erase vT).erase wT
  have hrem_card : rem.card = 3 := by
    have hvmem : vT ∈ (Finset.univ : Finset T) := Finset.mem_univ vT
    have hwmem : wT ∈ Finset.univ.erase vT := Finset.mem_erase.mpr ⟨hvwT.symm, Finset.mem_univ wT⟩
    have h1 : (Finset.univ.erase vT).card + 1 = Fintype.card T := Finset.card_erase_add_one hvmem
    have h2 : rem.card + 1 = (Finset.univ.erase vT).card := Finset.card_erase_add_one hwmem
    omega
  let eRem : Fin 3 ≃ rem := (Fintype.equivFinOfCardEq (by simpa using hrem_card)).symm
  let uT : Fin 5 → T := ![vT, wT, (eRem 0).1, (eRem 1).1, (eRem 2).1]
  have huT_inj : Function.Injective uT := by
    intro a b hab
    have hmem_rem : ∀ k : Fin 3, (eRem k).1 ≠ vT ∧ (eRem k).1 ≠ wT := fun k => by
      have hk := (eRem k).2
      exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
    fin_cases a <;> fin_cases b <;> try rfl
    · exact (hvwT hab).elim
    · exact ((hmem_rem 0).1 hab.symm).elim
    · exact ((hmem_rem 1).1 hab.symm).elim
    · exact ((hmem_rem 2).1 hab.symm).elim
    · exact (hvwT hab.symm).elim
    · exact ((hmem_rem 0).2 hab.symm).elim
    · exact ((hmem_rem 1).2 hab.symm).elim
    · exact ((hmem_rem 2).2 hab.symm).elim
    · exact ((hmem_rem 0).1 hab).elim
    · exact ((hmem_rem 0).2 hab).elim
    · exact absurd (eRem.injective (Subtype.ext hab)) (by decide)
    · exact absurd (eRem.injective (Subtype.ext hab)) (by decide)
    · exact ((hmem_rem 1).1 hab).elim
    · exact ((hmem_rem 1).2 hab).elim
    · exact absurd (eRem.injective (Subtype.ext hab)) (by decide)
    · exact absurd (eRem.injective (Subtype.ext hab)) (by decide)
    · exact ((hmem_rem 2).1 hab).elim
    · exact ((hmem_rem 2).2 hab).elim
    · exact absurd (eRem.injective (Subtype.ext hab)) (by decide)
    · exact absurd (eRem.injective (Subtype.ext hab)) (by decide)
  let eT : Fin 5 ≃ T := Equiv.ofBijective uT
    ((Fintype.bijective_iff_injective_and_card uT).mpr ⟨huT_inj, by simp [hcardT]⟩)
  let b5 : Module.Basis (Fin 5) F (Fin 5 → F) := b.reindex eT.symm
  have hb5_apply : ∀ j : Fin 5, b5 j = (uT j).1 := by
    intro j
    change (b.reindex eT.symm) j = (uT j).1
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Module.Basis.extend_apply_self hliS (eT j)
  let M0 : Matrix (Fin 5) (Fin 5) F := Matrix.of fun i j => b5 j i
  have hM0_det : M0.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hlin : ∑ j : Fin 5, x j • b5 j = 0 := by
      ext i
      have hi := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M0, mul_comm]
    have hzero := (Fintype.linearIndependent_iff.mp b5.linearIndependent) x hlin
    exact hx0 (funext hzero)
  let M : Matrix (Fin 5) (Fin 5) F := M0 * Matrix.diagonal ![1, 1, 1, 1, M0.det⁻¹]
  have hM_det : M.det = 1 := by
    simp [M, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_five, mul_inv_cancel₀ hM0_det]
  refine ⟨⟨M, hM_det⟩, ?_, ?_⟩
  · ext i
    rw [Matrix.SpecialLinearGroup.coe_mk, mulVec_e]
    simp [M, M0, Matrix.mul_diagonal, hb5_apply, uT, vT]
  · ext i
    rw [Matrix.SpecialLinearGroup.coe_mk, mulVec_e]
    simp [M, M0, Matrix.mul_diagonal, hb5_apply, uT, wT]

private lemma T12_mem_of_ne_bot (N : Subgroup G) (hN : N.Normal) (hne : N ≠ ⊥) :
    mkT 1 2 (by decide) 1 ∈ N := by
  have hexA : ∃ A ∈ N, A ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    intro A hA
    exact Subgroup.mem_bot.mpr (hall A hA)
  obtain ⟨A, hAN, hA1⟩ := hexA
  have hfifth : ∀ c : F, c ^ 5 = 1 → c = 1 := by decide
  have hns : ¬ ∃ c : F, (A : Matrix (Fin 5) (Fin 5) F) = c • (1 : Matrix (Fin 5) (Fin 5) F) := by
    rintro ⟨c, hc⟩
    have hdet : c ^ 5 = 1 := by
      have h1 := A.2
      rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
      exact h1
    have hc1 : c = 1 := hfifth c hdet
    apply hA1
    apply G_ext
    rw [hc, hc1, one_smul, Matrix.SpecialLinearGroup.coe_one]
  obtain ⟨v, hli⟩ := exists_noncollinear_vec (A : Matrix (Fin 5) (Fin 5) F) hns
  obtain ⟨B, hB0, hB1⟩ := exists_SL_sending_e0_e1 v ((A : Matrix (Fin 5) (Fin 5) F) *ᵥ v) hli
  let A' : G := B⁻¹ * A * B
  have hA'N : A' ∈ N := by
    have : A' = B⁻¹ * A * (B⁻¹)⁻¹ := by simp [A']
    rw [this]
    exact hN.conj_mem _ hAN B⁻¹
  have hA'e0 : (A' : Matrix (Fin 5) (Fin 5) F) *ᵥ Pi.single 0 1 = Pi.single 1 1 := by
    have hA'def : A' = B⁻¹ * A * B := rfl
    rw [hA'def, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB0, ← hB1, Matrix.mulVec_mulVec,
      inv_coe_mul, Matrix.one_mulVec]
  have hA'col0 : ∀ i : Fin 5, (A' : Matrix (Fin 5) (Fin 5) F) i 0 = if i = 1 then 1 else 0 := by
    intro i
    have := congrFun hA'e0 i
    rw [mulVec_e] at this
    rw [this]
    by_cases hi : i = 1
    · subst hi; simp
    · simp [hi, Pi.single_eq_of_ne hi]
  have hA'inv_col1 : ∀ i : Fin 5,
      ((A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) i 1 = if i = 0 then 1 else 0 := by
    intro i
    have h1 : ((A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
      rw [← hA'e0, Matrix.mulVec_mulVec, inv_coe_mul, Matrix.one_mulVec]
    have := congrFun h1 i
    rw [mulVec_e] at this
    rw [this]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, Pi.single_eq_of_ne hi]
  let T02 : G := mkT 0 2 (by decide) 1
  have hT02 : T02 = mkT 0 2 (by decide) 1 := rfl
  have hT02_coe : (T02 : Matrix (Fin 5) (Fin 5) F) = Matrix.transvection 0 2 1 := rfl
  have hT02inv_coe : ((T02⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) = Matrix.transvection 0 2 (-1) := by
    rw [hT02, mkT_inv, coe_mkT]
  let U : G := A' * T02 * A'⁻¹ * T02⁻¹
  have hUN : U ∈ N := by
    have h1 : A' * (T02 * A'⁻¹ * T02⁻¹) = U := by simp only [U, mul_assoc]
    rw [← h1]
    exact N.mul_mem hA'N (hN.conj_mem _ (N.inv_mem hA'N) T02)
  have hA'T02A'inv : ((A' * T02 * A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) =
      1 + Matrix.of (fun i j =>
        (if i = 1 then 1 else 0) * ((A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) 2 j) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      hT02_coe, Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, mul_coe_inv]
    apply congrArg (1 + ·)
    ext i j
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (2 : Fin 5)]
    · rw [Finset.sum_eq_single (0 : Fin 5)]
      · simp [hA'col0 i]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ 2)).elim
  have hU_col1 : ∀ i : Fin 5, (U : Matrix (Fin 5) (Fin 5) F) i 1 = if i = 1 then 1 else 0 := by
    intro i
    have hUcoe : (U : Matrix (Fin 5) (Fin 5) F) =
        ((A' * T02 * A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) *
        ((T02⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) :=
      Matrix.SpecialLinearGroup.coe_mul _ _
    rw [hUcoe, hA'T02A'inv, hT02inv_coe, mul_transvection_apply]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    have h2 : ((A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) 2 1 = 0 := by simpa using hA'inv_col1 2
    by_cases hi : i = 1
    · subst hi; simp [h2]
    · simp [hi]
  have hUinv_row0 : ∀ j : Fin 5,
      ((U⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) 0 j =
        (if j = 0 then 1 else 0) + (if j = 2 then 1 else 0) := by
    intro j
    have hUinv_eq : U⁻¹ = T02 * (A' * T02⁻¹ * A'⁻¹) := by
      apply inv_eq_of_mul_eq_one_right
      simp only [U, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel]
    have hA'T02invA'inv : ((A' * T02⁻¹ * A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) =
        1 + Matrix.of (fun i j =>
          (if i = 1 then 1 else 0) * -((A'⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) 2 j) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        hT02inv_coe, Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, mul_coe_inv]
      apply congrArg (1 + ·)
      ext i k
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (2 : Fin 5)]
      · rw [Finset.sum_eq_single (0 : Fin 5)]
        · simp [hA'col0 i]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact (h (Finset.mem_univ 2)).elim
    rw [hUinv_eq, Matrix.SpecialLinearGroup.coe_mul, hA'T02invA'inv,
      hT02_coe, Matrix.transvection_mul_apply_same]
    simp [Matrix.one_apply, eq_comm]
  let T10 : G := mkT 1 0 (by decide) 1
  have hT10 : T10 = mkT 1 0 (by decide) 1 := rfl
  have hT10_coe : (T10 : Matrix (Fin 5) (Fin 5) F) = Matrix.transvection 1 0 1 := rfl
  have hT10inv_coe : ((T10⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) = Matrix.transvection 1 0 (-1) := by
    rw [hT10, mkT_inv, coe_mkT]
  let W : G := U * T10 * U⁻¹ * T10⁻¹
  have hWN : W ∈ N := by
    have h1 : U * (T10 * U⁻¹ * T10⁻¹) = W := by simp only [W, mul_assoc]
    rw [← h1]
    exact N.mul_mem hUN (hN.conj_mem _ (N.inv_mem hUN) T10)
  have hW_eq : W = mkT 1 2 (by decide) 1 := by
    have hUTU : ((U * T10 * U⁻¹ : G) : Matrix (Fin 5) (Fin 5) F) =
        1 + Matrix.single 1 0 (1 : F) + Matrix.single 1 2 (1 : F) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        hT10_coe, Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
        mul_coe_inv, add_assoc]
      apply congrArg (1 + ·)
      ext i j
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.add_apply]
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · rw [Finset.sum_eq_single (1 : Fin 5)]
        · simp only [hU_col1 i, hUinv_row0 j]
          by_cases hi : i = 1
          · subst hi; simp [eq_comm]
          · simp [hi, Ne.symm hi]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ 1)).elim
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    apply G_ext
    have hWdef : W = (U * T10 * U⁻¹) * T10⁻¹ := rfl
    rw [hWdef, Matrix.SpecialLinearGroup.coe_mul, hUTU, hT10inv_coe, coe_mkT]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transvection, Matrix.single_apply, Fin.sum_univ_five]
  rw [← hW_eq]
  exact hWN

private lemma isSimple_G : IsSimpleGroup G := by
  have : Nontrivial G := ⟨⟨1, mkT 1 2 (by decide) 1, by
    intro h
    have h12 := congrArg (fun M : G => (M : Matrix (Fin 5) (Fin 5) F) 1 2) h
    simp [mkT, Matrix.transvection] at h12⟩⟩
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    exact closure_transvections_eq_top N
      (all_transvections_of_T12 N hN (T12_mem_of_ne_bot N hN hbot))

private def xMat : Matrix (Fin 5) (Fin 5) F := Matrix.diagonal ![2, 2, 8, 9, 16]

private lemma xMat_det : xMat.det = 1 := by
  unfold xMat
  rw [Matrix.det_diagonal, Fin.prod_univ_five]
  decide

private def xG : G := ⟨xMat, xMat_det⟩

private lemma coe_xG : ((xG : G) : Matrix (Fin 5) (Fin 5) F) = xMat := rfl

private lemma xG_order : orderOf xG = 8 := by
  have hpow8 : xG ^ 8 = 1 := by
    apply G_ext
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, coe_xG]
    unfold xMat
    rw [Matrix.diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hpow4 : xG ^ 4 ≠ 1 := by
    intro h
    have h0 := congrArg (fun M : G => (M : Matrix (Fin 5) (Fin 5) F) 0 0) h
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, coe_xG] at h0
    have hval : (xMat ^ 4) 0 0 = (16 : F) := by
      unfold xMat
      rw [Matrix.diagonal_pow]
      decide
    rw [hval] at h0
    exact absurd h0 (by decide)
  have hdvd : orderOf xG ∣ 8 := orderOf_dvd_of_pow_eq_one hpow8
  have hndvd4 : ¬ orderOf xG ∣ 4 := fun h => hpow4 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hpos : 0 < orderOf xG := orderOf_pos xG
  have hle : orderOf xG ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf xG <;> simp_all

private lemma xG_sq_conj_inv : IsConj (xG ^ 2) (xG ^ 2)⁻¹ := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hsign : Equiv.Perm.sign σ = 1 := by
    simp only [σ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 3)]
    decide
  let p : G := ⟨σ.permMatrix F, by rw [Matrix.det_permutation, hsign]; simp⟩
  have hinv6 : (xG ^ 2)⁻¹ = xG ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    have h8 : xG ^ 8 = 1 := by
      rw [← xG_order]
      exact pow_orderOf_eq_one xG
    exact h8
  have hcomm : p * xG ^ 2 = xG ^ 6 * p := by
    apply G_ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow, coe_xG]
    dsimp [p]
    unfold xMat
    rw [Matrix.diagonal_pow, Matrix.diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, Matrix.mul_apply, Equiv.Perm.permMatrix, Fin.sum_univ_five] <;> decide
  rw [isConj_iff]
  refine ⟨p, ?_⟩
  rw [hinv6, hcomm, mul_inv_cancel_right]

private lemma trace_eq_of_isConj {y z : G} (h : IsConj y z) :
    Matrix.trace (y : Matrix (Fin 5) (Fin 5) F) = Matrix.trace (z : Matrix (Fin 5) (Fin 5) F) := by
  rw [isConj_iff] at h
  obtain ⟨g, rfl⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, inv_coe_mul, Matrix.one_mul]

private lemma not_isConj_pow (k : ℕ) (htr : Matrix.trace (xMat ^ k) ≠ Matrix.trace xMat) :
    ¬ IsConj xG (xG ^ k) := by
  intro h
  have h1 := trace_eq_of_isConj h
  rw [Matrix.SpecialLinearGroup.coe_pow, coe_xG] at h1
  exact htr h1.symm

end Sub1Mo156682

theorem OMA.solution : type_of% @OMA.S_mo_156682.main := by
  refine ⟨Sub1Mo156682.G, inferInstance, inferInstance, Sub1Mo156682.isSimple_G,
    Sub1Mo156682.xG, Sub1Mo156682.xG_order, Sub1Mo156682.xG_sq_conj_inv, ?_, ?_, ?_⟩
  · exact Sub1Mo156682.not_isConj_pow 3 (by
      unfold Sub1Mo156682.xMat
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_five, Fin.sum_univ_five]
      decide)
  · exact Sub1Mo156682.not_isConj_pow 5 (by
      unfold Sub1Mo156682.xMat
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_five, Fin.sum_univ_five]
      decide)
  · exact Sub1Mo156682.not_isConj_pow 7 (by
      unfold Sub1Mo156682.xMat
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_five, Fin.sum_univ_five]
      decide)
