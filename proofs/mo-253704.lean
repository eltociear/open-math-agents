import OMAStatements.S_mo_253704
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

namespace OMA.P_mo_253704
open OMA.S_mo_253704

universe u v

section basic
variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- one-dimensional endomorphism space, spanned by the identity -/
def OneDim (k : Type v) [Field k] [Linear k C] (X : C) : Prop :=
  𝟙 X ≠ 0 ∧ ∀ g : X ⟶ X, ∃ c : k, g = c • 𝟙 X

theorem oneDim_iff (X : C) : Nonempty ((X ⟶ X) ≃ₗ[k] k) ↔ OneDim k X := by
  constructor
  · rintro ⟨φ⟩
    have ha : φ (𝟙 X) ≠ 0 := by
      intro ha
      have h1 : 𝟙 X = 0 := φ.injective (by rw [ha, map_zero])
      have h2 : φ.symm 1 = 0 := by rw [← Category.comp_id (φ.symm 1), h1, Limits.comp_zero]
      have h3 := congrArg φ h2
      simp at h3
    refine ⟨fun h => ha (by rw [h, map_zero]), fun g => ⟨φ g / φ (𝟙 X), φ.injective ?_⟩⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha]
  · rintro ⟨h1, h2⟩
    let L : k →ₗ[k] (X ⟶ X) := LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X)
    have inj : Function.Injective L := by
      intro a b hab
      simp only [L, LinearMap.toSpanSingleton_apply] at hab
      by_contra hne
      apply h1
      have h0 : (a - b) • 𝟙 X = 0 := by rw [sub_smul, hab, sub_self]
      have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
      rw [← one_smul k (𝟙 X), ← inv_mul_cancel₀ hne', mul_smul, h0, smul_zero]
    have surj : Function.Surjective L := fun g => by
      obtain ⟨c, hc⟩ := h2 g
      exact ⟨c, by simp [L, hc]⟩
    exact ⟨(LinearEquiv.ofBijective L ⟨inj, surj⟩).symm⟩

variable [HasShift C ℤ]

theorem pl_iff (S : C ⥤ C) (g : ℤ) (e : S ≅ shiftFunctor C g) (P : C) :
    IsPointLike k S P ↔
      (∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0) ∧ Nonempty ((P ⟶ P) ≃ₗ[k] k) :=
  ⟨fun h => h.2, fun h => ⟨⟨g, ⟨e.app P⟩⟩, h⟩⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]

theorem oneDim_shift (X : C) (m : ℤ) : OneDim k X ↔ OneDim k (X⟦m⟧) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((shiftFunctor C m).map_injective
      (by rw [(shiftFunctor C m).map_id X, h, Functor.map_zero])), fun g => ?_⟩
    obtain ⟨c, hc⟩ := h2 ((shiftFunctor C m).preimage g)
    refine ⟨c, ?_⟩
    rw [← (shiftFunctor C m).map_preimage g, hc, Functor.map_smul, (shiftFunctor C m).map_id X]
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [← (shiftFunctor C m).map_id X, h, Functor.map_zero]),
      fun g => ?_⟩
    obtain ⟨c, hc⟩ := h2 ((shiftFunctor C m).map g)
    refine ⟨c, (shiftFunctor C m).map_injective ?_⟩
    rw [hc, Functor.map_smul, (shiftFunctor C m).map_id X]

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] in
theorem negvan_shift (X : C) (m : ℤ) :
    (∀ i : ℤ, i < 0 → ∀ f : X ⟶ X⟦i⟧, f = 0) ↔
      (∀ i : ℤ, i < 0 → ∀ f : X⟦m⟧ ⟶ X⟦m⟧⟦i⟧, f = 0) := by
  constructor
  · intro h i hi f
    let e : X⟦m⟧⟦i⟧ ≅ X⟦i⟧⟦m⟧ := (shiftFunctorComm C m i).app X
    have h0 : f ≫ e.hom = 0 := by
      rw [← (shiftFunctor C m).map_preimage (f ≫ e.hom),
        h i hi ((shiftFunctor C m).preimage (f ≫ e.hom)), Functor.map_zero]
    exact (cancel_mono e.hom).1 (h0.trans zero_comp.symm)
  · intro h i hi f
    let e : X⟦m⟧⟦i⟧ ≅ X⟦i⟧⟦m⟧ := (shiftFunctorComm C m i).app X
    apply (shiftFunctor C m).map_injective
    rw [Functor.map_zero]
    have h0 := h i hi ((shiftFunctor C m).map f ≫ e.inv)
    exact (cancel_mono e.inv).1 (h0.trans zero_comp.symm)

theorem pl_shift (S : C ⥤ C) (g : ℤ) (e : S ≅ shiftFunctor C g) (P : C) (m : ℤ) :
    IsPointLike k S P ↔ IsPointLike k S (P⟦m⟧) := by
  rw [pl_iff S g e, pl_iff S g e, negvan_shift P m, oneDim_iff, oneDim_iff, oneDim_shift P m]

end basic

section tri
variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C]

theorem le_sh (t : TStructure C) {X : C} {n : ℤ} (hX : t.IsLE X n) (a n' : ℤ)
    (h : a + n' = n) : t.IsLE (X⟦a⟧) n' := by
  have := hX; exact t.isLE_shift X n a n' h

theorem ge_sh (t : TStructure C) {X : C} {n : ℤ} (hX : t.IsGE X n) (a n' : ℤ)
    (h : a + n' = n) : t.IsGE (X⟦a⟧) n' := by
  have := hX; exact t.isGE_shift X n a n' h

theorem part3 (S : C ⥤ C) (g : ℤ) (t : TStructure C) (e : S ≅ shiftFunctor C g)
    (L : C) (m : ℤ) (hL0 : t.IsLE L 0) (hL1 : t.IsGE L 0)
    (hL : Nonempty ((L ⟶ L) ≃ₗ[k] k)) : IsPointLike k S (L⟦m⟧) := by
  rw [← pl_shift S g e L m, pl_iff S g e]
  refine ⟨fun i hi f => ?_, hL⟩
  exact t.zero_of_isLE_of_isGE f 0 (-i) (by omega) hL0 (ge_sh t hL1 i (-i) (by omega))

theorem part4 (S : C ⥤ C) (g : ℤ) (t : TStructure C) (eS : S ≅ shiftFunctor C g) (A B : C)
    (hA0 : t.IsLE A 0) (hA1 : t.IsGE A 0) (hB0 : t.IsLE B 0) (hB1 : t.IsGE B 0)
    (hAk : Nonempty ((A ⟶ A) ≃ₗ[k] k)) (hBk : Nonempty ((B ⟶ B) ≃ₗ[k] k))
    (hAB : ∀ f : A ⟶ B, f = 0) (hAB1 : ∀ f : A ⟶ B⟦(1 : ℤ)⟧, f = 0)
    (e : A ⟶ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) (he : e ≠ 0) :
    ∃ P : C, IsPointLike k S P ∧
      ∀ (L : C) (m : ℤ), t.IsLE L 0 → t.IsGE L 0 → IsEmpty (P ≅ L⟦m⟧) := by
  obtain ⟨P, ι, π, hT⟩ := distinguished_cocone_triangle₂ e
  rw [oneDim_iff] at hAk hBk
  have hB1le : t.IsLE (B⟦(1 : ℤ)⟧) (-1) := le_sh t hB0 1 (-1) (by norm_num)
  have hB1ge : t.IsGE (B⟦(1 : ℤ)⟧) (-1) := ge_sh t hB1 1 (-1) (by norm_num)
  have hzBA : ∀ f : B⟦(1 : ℤ)⟧ ⟶ A, f = 0 := fun f =>
    t.zero_of_isLE_of_isGE f (-1) 0 (by norm_num) hB1le hA1
  have hπe : π ≫ e = 0 := comp_distTriang_mor_zero₂₃ _ hT
  -- π ≠ 0
  have hπ : π ≠ 0 := by
    intro h0
    obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₃ _ hT (𝟙 A)
      (by change π ≫ 𝟙 A = 0; rw [h0]; exact Limits.zero_comp)
    have hg0 : g' = 0 := t.zero_of_isLE_of_isGE g' (-2) 0 (by norm_num)
      (le_sh t hB1le 1 (-2) (by norm_num)) hA1
    exact hAk.1 (by rw [hg', hg0, comp_zero] <;> rfl)
  -- ι ≠ 0
  have hι : ι ≠ 0 := by
    intro h0
    obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT)
      (𝟙 (B⟦(1 : ℤ)⟧)) (by change 𝟙 _ ≫ ι = 0; rw [h0]; exact Limits.comp_zero)
    have hg0 : g' = 0 := t.zero_of_isLE_of_isGE g' (-1) 1 (by norm_num) hB1le
      (ge_sh t hA1 (-1) 1 (by norm_num))
    have h1 : 𝟙 (B⟦(1 : ℤ)⟧) = 0 := by rw [hg', hg0, zero_comp] <;> rfl
    exact ((oneDim_shift B 1).1 hBk).1 h1
  have hP1 : 𝟙 P ≠ 0 := fun h => hπ (by rw [← Category.id_comp π, h, zero_comp] <;> rfl)
  have hPscal : ∀ f : P ⟶ P, ∃ c : k, f = c • 𝟙 P := by
    intro f
    obtain ⟨g1, hg1⟩ : ∃ g1 : B⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧, ι ≫ f = g1 ≫ ι :=
      Triangle.coyoneda_exact₂ _ hT (ι ≫ f) (hzBA _)
    obtain ⟨c, hc⟩ := ((oneDim_shift B 1).1 hBk).2 g1
    refine ⟨c, ?_⟩
    rw [← sub_eq_zero]
    have hf0 : ι ≫ (f - c • 𝟙 P) = 0 := by
      rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id]
      change ι ≫ f - c • ι = 0
      rw [hg1, hc, Linear.smul_comp, Category.id_comp]
      exact sub_self _
    obtain ⟨h, hh⟩ : ∃ h : A ⟶ P, f - c • 𝟙 P = π ≫ h :=
      Triangle.yoneda_exact₂ _ hT (f - c • 𝟙 P) hf0
    obtain ⟨d, hd⟩ := hAk.2 (h ≫ π)
    have hd0 : d = 0 := by
      by_contra hne
      apply he
      have h2 : d • e = 0 := by
        calc d • e = (d • 𝟙 A) ≫ e := by rw [Linear.smul_comp, Category.id_comp]
          _ = (h ≫ π) ≫ e := by rw [hd]
          _ = 0 := by rw [Category.assoc, hπe, comp_zero]
      rw [← one_smul k e, ← inv_mul_cancel₀ hne, mul_smul, h2, smul_zero]
    rw [hd0, zero_smul] at hd
    obtain ⟨g2, hg2⟩ : ∃ g2 : A ⟶ B⟦(1 : ℤ)⟧, h = g2 ≫ ι :=
      Triangle.coyoneda_exact₂ _ hT h hd
    rw [hh, hg2, hAB1 g2, zero_comp, comp_zero] <;> rfl
  have hneg : ∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0 := by
    intro i hi f
    have hT' := Triangle.shift_distinguished _ hT i
    have hAi : t.IsGE (A⟦i⟧) (-i) := ge_sh t hA1 i (-i) (by omega)
    have hB1i : t.IsGE (B⟦(1 : ℤ)⟧⟦i⟧) (-1 - i) := ge_sh t hB1ge i (-1 - i) (by omega)
    obtain ⟨g1, hg1⟩ := Triangle.coyoneda_exact₂ _ hT' (ι ≫ f)
      (t.zero_of_isLE_of_isGE _ (-1) (-i) (by omega) hB1le hAi)
    have hg10 : g1 = 0 := t.zero_of_isLE_of_isGE g1 (-1) (-1 - i) (by omega) hB1le hB1i
    rw [hg10, zero_comp] at hg1
    obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ hT f hg1
    obtain ⟨g2, hg2⟩ := Triangle.coyoneda_exact₂ _ hT' h
      (t.zero_of_isLE_of_isGE _ 0 (-i) (by omega) hA0 hAi)
    have hg20 : g2 = 0 := by
      rcases (show i = -1 ∨ i ≤ -2 by omega) with hi1 | hi2
      · subst hi1
        let iso := (shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).app B
        exact (cancel_mono iso.hom).1 ((hAB (g2 ≫ iso.hom)).trans zero_comp.symm)
      · exact t.zero_of_isLE_of_isGE g2 0 (-1 - i) (by omega) hA0 hB1i
    rw [hh, hg2, hg20, zero_comp]; exact comp_zero
  refine ⟨P, ⟨⟨g, ⟨eS.app P⟩⟩, hneg, (oneDim_iff P).2 ⟨hP1, hPscal⟩⟩, ?_⟩
  intro L m hL0 hL1
  refine ⟨fun φ => ?_⟩
  rcases le_or_gt m 0 with hm | hm
  · apply hι
    have hLm : t.IsGE (L⟦m⟧) (-m) := ge_sh t hL1 m (-m) (by omega)
    have h0 : ι ≫ φ.hom = 0 := t.zero_of_isLE_of_isGE _ (-1) (-m) (by omega) hB1le hLm
    exact (cancel_mono φ.hom).1 (h0.trans zero_comp.symm)
  · apply hπ
    have hLm : t.IsLE (L⟦m⟧) (-m) := le_sh t hL0 m (-m) (by omega)
    have h0 : φ.inv ≫ π = 0 := t.zero_of_isLE_of_isGE _ (-m) 0 (by omega) hLm hA1
    exact (cancel_epi φ.inv).1 (h0.trans comp_zero.symm)

end tri

end OMA.P_mo_253704

open OMA.P_mo_253704 in
/-- Calabi-Yau Serre functor makes the first condition automatic; shifts are k-linear
equivalences; the cone of a nonzero Ext² class is analysed with the long exact Hom sequences
and t-structure vanishing. -/
theorem OMA.solution : type_of% @OMA.S_mo_253704.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ C _ _ _ _ S g ⟨e⟩ P
    exact pl_iff S g e P
  · intro k _ C _ _ _ _ _ _ S g ⟨e⟩ P m
    exact pl_shift S g e P m
  · intro k _ C _ _ _ _ _ _ _ _ S g t ⟨e⟩ L m hL0 hL1 hL
    exact part3 S g t e L m hL0 hL1 hL
  · intro k _ C _ _ _ _ _ _ _ _ S g t ⟨e⟩ A B hA0 hA1 hB0 hB1 hAk hBk hAB hAB1 x hx
    exact part4 S g t e A B hA0 hA1 hB0 hB1 hAk hBk hAB hAB1 x hx
