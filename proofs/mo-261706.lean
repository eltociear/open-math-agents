import OMAStatements.S_mo_261706
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_261706
open OMA.S_mo_261706

universe u v

section
variable {U R : Type u} [CommRing R] {α : CechCocycle2 U R}

theorem hom_ext' {M N : CocycleTwistedMod U R α} (f g : CocycleTwistedModHom M N)
    (h : ∀ u, f.app u = g.app u) : f = g := by
  cases f; cases g; congr; funext u; exact h u

@[simp] theorem comp_app' {M N P : CocycleTwistedMod U R α} (f : M ⟶ N) (g : N ⟶ P) (u : U) :
    (f ≫ g).app u = f.app u ≫ g.app u := rfl

@[simp] theorem id_app' (M : CocycleTwistedMod U R α) (u : U) :
    CocycleTwistedModHom.app (𝟙 M) u = 𝟙 (M.fiber u) := rfl

variable {I : Type u}

noncomputable def coprodObj (F : Discrete I ⥤ CocycleTwistedMod U R α) :
    CocycleTwistedMod U R α where
  fiber u := ∐ fun i : I => (F.obj ⟨i⟩).fiber u
  trans u v := Sigma.mapIso fun i => (F.obj ⟨i⟩).trans u v
  trans_refl u := by
    ext1; apply Sigma.hom_ext; intro i
    simp [CocycleTwistedMod.trans_refl]
  trans_cocycle u v w := by
    apply Sigma.hom_ext; intro i
    simp only [Limits.Sigma.ι_mapIso_hom_assoc, Limits.Sigma.ι_mapIso_hom,
      Linear.comp_smul]
    rw [← Category.assoc, (F.obj ⟨i⟩).trans_cocycle, Linear.smul_comp]

noncomputable def coprodCocone (F : Discrete I ⥤ CocycleTwistedMod U R α) : Cocone F where
  pt := coprodObj F
  ι := Discrete.natTrans fun j =>
    { app := fun u => Sigma.ι (fun i : I => (F.obj ⟨i⟩).fiber u) j.as
      comm := fun u v => by simp [coprodObj] }

def isColimitOfFibers {F : Discrete I ⥤ CocycleTwistedMod U R α} (c : Cocone F)
    (h : ∀ u, IsColimit (Cofan.mk (c.pt.fiber u) (fun i => (c.ι.app ⟨i⟩).app u) :
      Cofan fun i => (F.obj ⟨i⟩).fiber u)) : IsColimit c where
  desc s :=
    { app := fun u => (h u).desc (Cofan.mk (s.pt.fiber u) fun i => (s.ι.app ⟨i⟩).app u)
      comm := fun u v => by
        apply (h u).hom_ext
        rintro ⟨i⟩
        have e1 := (h u).fac (Cofan.mk (s.pt.fiber u) fun i => (s.ι.app ⟨i⟩).app u) ⟨i⟩
        have e2 := (h v).fac (Cofan.mk (s.pt.fiber v) fun i => (s.ι.app ⟨i⟩).app v) ⟨i⟩
        simp only [Cofan.mk_ι_app] at e1 e2 ⊢
        have hs : (s.ι.app ⟨i⟩).app u ≫ (s.pt.trans u v).hom =
            ((F.obj ⟨i⟩).trans u v).hom ≫ (s.ι.app ⟨i⟩).app v := (s.ι.app ⟨i⟩).comm u v
        have hc : (c.ι.app ⟨i⟩).app u ≫ (c.pt.trans u v).hom =
            ((F.obj ⟨i⟩).trans u v).hom ≫ (c.ι.app ⟨i⟩).app v := (c.ι.app ⟨i⟩).comm u v
        rw [reassoc_of% e1, hs, reassoc_of% hc, e2] }
  fac s j := by
    apply hom_ext'; intro u
    have e1 := (h u).fac (Cofan.mk (s.pt.fiber u) fun i => (s.ι.app ⟨i⟩).app u) ⟨j.as⟩
    simpa using e1
  uniq s m hm := by
    apply hom_ext'; intro u
    apply (h u).hom_ext
    rintro ⟨i⟩
    have e1 := (h u).fac (Cofan.mk (s.pt.fiber u) fun i => (s.ι.app ⟨i⟩).app u) ⟨i⟩
    simp only [Cofan.mk_ι_app] at e1 ⊢
    rw [e1, ← hm ⟨i⟩]; rfl

noncomputable def coprodIsColimit (F : Discrete I ⥤ CocycleTwistedMod U R α) :
    IsColimit (coprodCocone F) :=
  isColimitOfFibers _ fun u => coproductIsCoproduct (fun i : I => (F.obj ⟨i⟩).fiber u)

theorem hasCol : HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) :=
  ⟨fun F => HasColimit.mk ⟨coprodCocone F, coprodIsColimit F⟩⟩

noncomputable def evalIsColimit (F : Discrete I ⥤ CocycleTwistedMod U R α) :
    IsColimit ((untwistEval U R α).mapCocone (coprodCocone F)) where
  desc s := fun u => Sigma.desc fun i => (s.ι.app ⟨i⟩) u
  fac s j := by
    funext u
    exact Limits.Sigma.ι_desc (fun i => (s.ι.app ⟨i⟩) u) j.as
  uniq s m hm := by
    funext u
    apply Sigma.hom_ext; intro i
    exact (congrFun (hm ⟨i⟩) u).trans (Limits.Sigma.ι_desc (fun i => s.ι.app ⟨i⟩ u) i).symm

theorem evalPres : PreservesColimitsOfShape (Discrete I) (untwistEval U R α) :=
  ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (coprodIsColimit F) (evalIsColimit F)⟩

theorem evalRefl : (untwistEval U R α).ReflectsIsomorphisms := by
  constructor
  intro M N f hf
  let g : ∀ u, N.fiber u ⟶ M.fiber u := fun u => inv ((untwistEval U R α).map f) u
  have h1 : ∀ u, f.app u ≫ g u = 𝟙 _ := fun u =>
    congrFun (IsIso.hom_inv_id ((untwistEval U R α).map f)) u
  have h2 : ∀ u, g u ≫ f.app u = 𝟙 _ := fun u =>
    congrFun (IsIso.inv_hom_id ((untwistEval U R α).map f)) u
  let ginv : N ⟶ M :=
    { app := g
      comm := fun u v => by
        have hf : f.app u ≫ (N.trans u v).hom = (M.trans u v).hom ≫ f.app v := f.comm u v
        have e : g u ≫ (M.trans u v).hom = g u ≫ (M.trans u v).hom ≫ f.app v ≫ g v := by
          rw [h1, Category.comp_id]
        rw [e, ← Category.assoc (M.trans u v).hom, ← hf, Category.assoc,
          ← Category.assoc (g u), h2, Category.id_comp] }
  exact ⟨ginv, hom_ext' _ _ h1, hom_ext' _ _ h2⟩

end

theorem part3 {U R S : Type u} [CommRing R] [CommRing S]
    (ρ : R →+* S) (α : CechCocycle2 U R) (I : Type u) :
    (untwistEval U R α).ReflectsIsomorphisms ∧
      Nonempty (HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α)) ∧
      PreservesColimitsOfShape (Discrete I) (untwistEval U R α) ∧
      Nonempty (twistedPushforward ρ α ⋙ untwistEval U R α ≅
        untwistEval U S (α.map ρ) ⋙ untwistedCoverPushforward U ρ) ∧
      PreservesColimitsOfShape (Discrete I) (twistedPushforward ρ α) := by
  refine ⟨evalRefl, ⟨hasCol⟩, evalPres, ⟨Iso.refl _⟩, ?_⟩
  constructor
  intro F
  refine preservesColimit_of_preserves_colimit_cocone (coprodIsColimit F)
    (isColimitOfFibers _ fun u => ?_)
  exact isColimitOfHasCoproductOfPreservesColimit (ModuleCat.restrictScalars.{u} ρ)
    (fun i : I => (F.obj ⟨i⟩).fiber u)

end OMA.P_mo_261706

open CategoryTheory CategoryTheory.Limits in
/-- Descent along a conservative coproduct-preserving functor; Mathlib facts for
restriction of scalars; explicit fiberwise coproducts of cocycle-twisted modules. -/
theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro DXα DYβ DXU DU _ _ _ _ I _ _ Rf RfU uY uX _ _ _ _ ⟨e⟩
    have r : ReflectsColimitsOfShape (Discrete I) uY :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    have p1 : PreservesColimitsOfShape (Discrete I) (Rf ⋙ uY) :=
      preservesColimitsOfShape_of_natIso e.symm
    have p2 : PreservesColimitsOfShape (Discrete I) Rf :=
      preservesColimitsOfShape_of_reflects_of_preserves Rf uY
    refine ⟨r, p2, fun F => ?_⟩
    exact (inferInstance : IsIso (sigmaComparison Rf F))
  · intro R S A B _ _ _ _ φ ηR ηS ψ I h
    refine ⟨inferInstance, inferInstance, ⟨?_⟩, inferInstance⟩
    exact (ModuleCat.restrictScalarsComp' ηR ψ (ψ.comp ηR) rfl).symm ≪≫
      eqToIso (by rw [h]) ≪≫ ModuleCat.restrictScalarsComp' φ ηS (ηS.comp φ) rfl
  · intro U R S _ _ ρ α I
    exact OMA.P_mo_261706.part3 ρ α I
