import OMAStatements.S_mo_429437
import Mathlib

namespace OMA.P_mo_429437

open CategoryTheory OMA.S_mo_429437

/-- the idempotent as an endomorphism of the unique object -/
def ie : (SingleObj.star IdemMon ⟶ SingleObj.star IdemMon) := IdemMon.idem

def g {D : Type} [SmallCategory D] {X : D} (e : X ⟶ X) : IdemMon → (X ⟶ X)
  | .one => 𝟙 X
  | .idem => e

def mk {D : Type} [SmallCategory D] (X : D) (e : X ⟶ X) (he : e ≫ e = e) : Idem ⥤ D where
  obj _ := X
  map f := g e f
  map_id _ := rfl
  map_comp := by
    intro a b c f f'
    revert f f'
    show ∀ f f' : IdemMon, g e (f' * f) = g e f ≫ g e f'
    intro f f'
    cases f <;> cases f'
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
    · exact he.symm

def toSig {D : Type} [SmallCategory D] (F : Idem ⥤ D) : Σ X : D, {e : X ⟶ X // e ≫ e = e} :=
  ⟨F.obj (SingleObj.star IdemMon), F.map ie, by
    rw [← F.map_comp]
    rfl⟩

theorem left_inv {D : Type} [SmallCategory D] (F : Idem ⥤ D) :
    mk (toSig F).1 (toSig F).2.1 (toSig F).2.2 = F := by
  have hm : ∀ f : IdemMon, (mk (toSig F).1 (toSig F).2.1 (toSig F).2.2).map
      (X := SingleObj.star IdemMon) (Y := SingleObj.star IdemMon) f =
      F.map (X := SingleObj.star IdemMon) (Y := SingleObj.star IdemMon) f := by
    intro f
    cases f
    · exact (F.map_id (SingleObj.star IdemMon)).symm
    · rfl
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b f => ?_)
  refine (hm f).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end OMA.P_mo_429437

/-- a functor out of the walking idempotent is determined by the image of the object and of the idempotent -/
theorem OMA.solution : type_of% @OMA.S_mo_429437.main := by
  intro D _
  exact ⟨{ toFun := OMA.P_mo_429437.toSig
           invFun := fun p => OMA.P_mo_429437.mk p.1 p.2.1 p.2.2
           left_inv := OMA.P_mo_429437.left_inv
           right_inv := fun p => by
             obtain ⟨X, e, he⟩ := p
             rfl }⟩
