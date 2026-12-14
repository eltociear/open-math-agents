import OMAStatements.S_mo_477612
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.Tactic

namespace OMA.P_mo_477612
open CategoryTheory OMA.S_mo_477612

theorem iso_mid {C : Type*} [Category C] {a b c d : C} (g : a ⟶ b) (h : b ⟶ c) (k : c ⟶ d)
    (h1 : IsIso (g ≫ h)) (h2 : IsIso (h ≫ k)) : IsIso h := by
  have er : (inv (g ≫ h) ≫ g) ≫ h = 𝟙 c := by rw [Category.assoc, IsIso.inv_hom_id]
  have el : h ≫ (k ≫ inv (h ≫ k)) = 𝟙 b := by rw [← Category.assoc, IsIso.hom_inv_id]
  have e : inv (g ≫ h) ≫ g = k ≫ inv (h ≫ k) := by
    calc inv (g ≫ h) ≫ g = (inv (g ≫ h) ≫ g) ≫ 𝟙 b := (Category.comp_id _).symm
      _ = (inv (g ≫ h) ≫ g) ≫ (h ≫ (k ≫ inv (h ≫ k))) := by rw [el]
      _ = ((inv (g ≫ h) ≫ g) ≫ h) ≫ (k ≫ inv (h ≫ k)) := (Category.assoc _ _ _).symm
      _ = k ≫ inv (h ≫ k) := by rw [er, Category.id_comp]
  exact ⟨⟨inv (g ≫ h) ≫ g, by rw [e]; exact el, er⟩⟩

theorem part2 {DX DqcX DY DqcY : Type*}
    [Category DX] [Category DqcX] [Category DY] [Category DqcY]
    (iX : DqcX ⥤ DX) (QX : DX ⥤ DqcX) [iX.Full] [iX.Faithful] (adjX : iX ⊣ QX)
    (iY : DqcY ⥤ DY) (QY : DY ⥤ DqcY) [iY.Full] [iY.Faithful] (adjY : iY ⊣ QY)
    (Lstar : DY ⥤ DX)
    (Lqc : DqcY ⥤ DqcX) (commL : iY ⋙ Lstar ≅ Lqc ⋙ iX)
    (θ : Lstar ⋙ QX ⟶ QY ⋙ Lqc)
    (hθ : ∀ M : DY,
      iX.map (θ.app M) ≫ commL.inv.app (QY.obj M) ≫ Lstar.map (adjY.counit.app M) =
        adjX.counit.app (Lstar.obj M))
    (M : DY) (hM : iX.essImage (Lstar.obj M)) :
    IsIso (Lstar.map (adjY.counit.app M)) := by
  have hεX : IsIso (adjX.counit.app (Lstar.obj M)) :=
    (adjX.isIso_counit_app_iff_mem_essImage).mpr hM
  have A : IsIso (iX.map (θ.app M) ≫
      (commL.inv.app (QY.obj M) ≫ Lstar.map (adjY.counit.app M))) := by
    rw [hθ M]; exact hεX
  have hεYN : IsIso (adjY.counit.app (iY.obj (QY.obj M))) :=
    (adjY.isIso_counit_app_iff_mem_essImage).mpr (iY.obj_mem_essImage _)
  have hεXN : IsIso (adjX.counit.app (Lstar.obj (iY.obj (QY.obj M)))) :=
    (adjX.isIso_counit_app_iff_mem_essImage).mpr ⟨Lqc.obj (QY.obj M), ⟨(commL.app (QY.obj M)).symm⟩⟩
  have B : IsIso (iX.map (θ.app (iY.obj (QY.obj M)))) := by
    have h' : IsIso (iX.map (θ.app (iY.obj (QY.obj M))) ≫
        (commL.inv.app (QY.obj (iY.obj (QY.obj M))) ≫
          Lstar.map (adjY.counit.app (iY.obj (QY.obj M))))) := by
      rw [hθ (iY.obj (QY.obj M))]; exact hεXN
    exact IsIso.of_isIso_comp_right _ (commL.inv.app (QY.obj (iY.obj (QY.obj M))) ≫
          Lstar.map (adjY.counit.app (iY.obj (QY.obj M))))
  have hQ : IsIso (QY.map (adjY.counit.app M)) := inferInstance
  have Cc : IsIso (iX.map (QX.map (Lstar.map (adjY.counit.app M))) ≫ iX.map (θ.app M)) := by
    have nat := θ.naturality (adjY.counit.app M)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at nat
    rw [← iX.map_comp, nat, iX.map_comp]
    infer_instance
  have hθM : IsIso (iX.map (θ.app M)) := iso_mid _ _ _ Cc A
  have h3 : IsIso (commL.inv.app (QY.obj M) ≫ Lstar.map (adjY.counit.app M)) :=
    IsIso.of_isIso_comp_left (iX.map (θ.app M)) _
  exact IsIso.of_isIso_comp_left (commL.inv.app (QY.obj M)) _

theorem pb_ext {C : Type*} [Category C] {P A B Z W : C} {top : P ⟶ A} {left : P ⟶ B}
    {right : A ⟶ Z} {bot : B ⟶ Z} (h : IsPullbackSquare top left right bot) (a b : W ⟶ P)
    (h1 : a ≫ top = b ≫ top) (h2 : a ≫ left = b ≫ left) : a = b := by
  have hc : (b ≫ top) ≫ right = (b ≫ left) ≫ bot := by
    rw [Category.assoc, Category.assoc, h.1]
  obtain ⟨w, _, hu⟩ := h.2 (b ≫ top) (b ≫ left) hc
  exact (hu a ⟨h1, h2⟩).trans (hu b ⟨rfl, rfl⟩).symm

theorem part5 {C : Type*} [Category C] {X Y S XXS YYS XXY : C}
    (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⟶ Y)
    (πX₁ πX₂ : XXS ⟶ X) (πY₁ πY₂ : YYS ⟶ Y) (ρ₁ ρ₂ : XXY ⟶ X)
    (fxf : XXS ⟶ YYS) (ι : XXY ⟶ XXS) (q : XXY ⟶ Y) (ΔYS : Y ⟶ YYS)
    (hX : IsPullbackSquare πX₁ πX₂ pX pX) (hY : IsPullbackSquare πY₁ πY₂ pY pY)
    (hρ : IsPullbackSquare ρ₁ ρ₂ f f)
    (e1 : fxf ≫ πY₁ = πX₁ ≫ f) (e2 : fxf ≫ πY₂ = πX₂ ≫ f)
    (i1 : ι ≫ πX₁ = ρ₁) (i2 : ι ≫ πX₂ = ρ₂) (hq : q = ρ₁ ≫ f)
    (d1 : ΔYS ≫ πY₁ = 𝟙 Y) (d2 : ΔYS ≫ πY₂ = 𝟙 Y) : IsPullbackSquare q ι ΔYS fxf := by
  subst hq
  refine ⟨pb_ext hY _ _ ?_ ?_, ?_⟩
  · simp only [Category.assoc, d1, Category.comp_id, e1, reassoc_of% i1]
  · simp only [Category.assoc, d2, Category.comp_id, e2, reassoc_of% i2]
    exact hρ.1
  · intro W u v huv
    have h1 : (v ≫ πX₁) ≫ f = u := by
      have := congrArg (· ≫ πY₁) huv
      simp only [Category.assoc, d1, Category.comp_id, e1] at this
      rw [Category.assoc]; exact this.symm
    have h2 : (v ≫ πX₂) ≫ f = u := by
      have := congrArg (· ≫ πY₂) huv
      simp only [Category.assoc, d2, Category.comp_id, e2] at this
      rw [Category.assoc]; exact this.symm
    obtain ⟨w, ⟨hw1, hw2⟩, hwu⟩ := hρ.2 (v ≫ πX₁) (v ≫ πX₂) (h1.trans h2.symm)
    refine ⟨w, ⟨?_, pb_ext hX _ _ ?_ ?_⟩, ?_⟩
    · rw [← Category.assoc, hw1, h1]
    · rw [Category.assoc, i1, hw1]
    · rw [Category.assoc, i2, hw2]
    · rintro w' ⟨_, b⟩
      apply hwu
      constructor
      · rw [← b, Category.assoc, i1]
      · rw [← b, Category.assoc, i2]

/-- A copy of a preorder living in `Type 1`, with morphisms in `Type`. -/
structure W (P : Type) : Type 1 where
  x : P

instance wcat (P : Type) [Preorder P] : Category.{0} (W P) where
  Hom a b := PLift (a.x ≤ b.x)
  id _ := ⟨le_refl _⟩
  comp f g := ⟨le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

instance wsub (P : Type) [Preorder P] (a b : W P) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by cases f; cases g; rfl⟩

def iYf : W Unit ⥤ W Bool where
  obj := fun _ => ⟨false⟩
  map := fun _ => ⟨le_refl _⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def QYf : W Bool ⥤ W Unit where
  obj := fun _ => ⟨()⟩
  map := fun _ => ⟨le_refl _⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

instance iYf_full : iYf.Full where
  map_surjective := by
    intro a b f
    exact ⟨⟨le_of_eq (Subsingleton.elim _ _)⟩, Subsingleton.elim _ _⟩

instance iYf_faithful : iYf.Faithful where
  map_injective := by
    intro a b f g _
    exact Subsingleton.elim _ _

def adjYf : iYf ⊣ QYf :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => ⟨le_of_eq (Subsingleton.elim _ _)⟩
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun M => ⟨Bool.false_le _⟩
                  naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := by ext; exact Subsingleton.elim _ _
      right_triangle := by ext; exact Subsingleton.elim _ _ }

theorem not_iso : ¬ IsIso ((𝟭 (W Bool)).map
    (adjYf.counit.app ((𝟭 (W Bool)).obj ((𝟭 (W Bool)).obj (⟨true⟩ : W Bool))))) := by
  intro h
  have h2 : (true : Bool) ≤ false := (inv ((𝟭 (W Bool)).map
    (adjYf.counit.app ((𝟭 (W Bool)).obj ((𝟭 (W Bool)).obj (⟨true⟩ : W Bool)))))).down
  exact absurd h2 (by decide)

end OMA.P_mo_477612

open CategoryTheory OMA.S_mo_477612 OMA.P_mo_477612 in
/-- The adjunction is obtained by restricting the composite adjunction along the fully faithful inclusion; the comparison maps are isomorphisms by a two-out-of-three argument on counits; a two-point poset gives the counterexample; the diagonal square is a pullback by the universal properties. -/
theorem OMA.solution : type_of% @OMA.S_mo_477612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro DX DqcX DY DqcY _ _ _ _ iX iY QY _ _ adjY Lstar Rpush adjΔ Lqc commL
    exact ⟨Adjunction.restrictFullyFaithful ((adjY.comp adjΔ).ofNatIsoLeft commL)
      (Functor.FullyFaithful.id _) (Functor.FullyFaithful.ofFullyFaithful iX)
      (Functor.leftUnitor _) (Functor.rightUnitor _).symm⟩
  · intro DX DqcX DY DqcY _ _ _ _ iX QX _ _ adjX iY QY _ _ adjY Lstar Rpush Lqc commL θ hθ F hF
    exact part2 iX QX adjX iY QY adjY Lstar Lqc commL θ hθ _ hF
  · intro DX DqcX DY DqcY _ _ _ _ iX iY QY _ _ adjY Lstar Rpush F hM
    have h : IsIso (adjY.counit.app (Rpush.obj (iX.obj F))) :=
      (adjY.isIso_counit_app_iff_mem_essImage).mpr hM
    exact ⟨h, inferInstance⟩
  · exact ⟨W Bool, W Bool, W Bool, W Unit, inferInstance, inferInstance, inferInstance,
      inferInstance, 𝟭 _, 𝟭 _, inferInstance, inferInstance, Adjunction.id, iYf, QYf,
      inferInstance, inferInstance, adjYf, 𝟭 _, 𝟭 _, Adjunction.id, iYf, Iso.refl _, ⟨true⟩,
      ⟨_, ⟨Iso.refl _⟩⟩, not_iso⟩
  · intro C _ X Y S XXS YYS XXY pX pY f πX₁ πX₂ πY₁ πY₂ ρ₁ ρ₂ fxf ι q ΔXS ΔYS ΔXY qc qs
      hX hY hρ e1 e2 i1 i2 hq dx1 dx2 d1 d2 dr1 dr2 stab canc hsY hcX hsXY
    have hpb := part5 pX pY f πX₁ πX₂ πY₁ πY₂ ρ₁ ρ₂ fxf ι q ΔYS hX hY hρ e1 e2 i1 i2 hq d1 d2
    have hΔ : ΔXY ≫ ι = ΔXS := by
      apply pb_ext hX
      · rw [Category.assoc, i1, dr1, dx1]
      · rw [Category.assoc, i2, dr2, dx2]
    refine ⟨hpb, hΔ, canc ΔXY ι ?_ (stab hpb hsY), hsXY⟩
    rw [hΔ]; exact hcX
