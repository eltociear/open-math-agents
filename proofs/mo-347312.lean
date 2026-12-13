import OMAStatements.S_mo_347312
import Mathlib

open CategoryTheory OMA.S_mo_347312 in
/-- Equip both object types with the chaotic category structure (one morphism between any two objects), for which the forgetful functor is trivially faithful; the last identity follows from the two commutation fields. -/
theorem OMA.solution : type_of% @OMA.S_mo_347312.main := by
  intro k _ A _ _
  constructor
  · let c1 : SmallCategory (PAObj k A) :=
      { Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := fun _ => rfl
        comp_id := fun _ => rfl
        assoc := fun _ _ _ => rfl }
    let c2 : SmallCategory (CUObj k A) :=
      { Hom := fun _ _ => Unit
        id := fun _ => ()
        comp := fun _ _ => ()
        id_comp := fun _ => rfl
        comp_id := fun _ => rfl
        assoc := fun _ _ _ => rfl }
    let F : @CategoryTheory.Functor (CUObj k A) c2 (PAObj k A) c1 :=
      { obj := fun X => X.base
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    exact ⟨c1, c2, F, fun X => rfl, fun X Y f g _ => Subsingleton.elim (α := Unit) f g⟩
  · intro X Y f
    rw [← f.map_elem, ← f.toPA.comm]
    rfl
