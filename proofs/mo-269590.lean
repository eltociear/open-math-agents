import OMAStatements.S_mo_269590
import Mathlib.Logic.Function.Basic

namespace OMA.P_mo_269590
open OMA.S_mo_269590

/-- The discrete simplicial set on a type. -/
def constS (S : Type) : SSet := ⟨fun _ => S, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩

def relOf (w : WeakMaps) : Relative where
  Obj := SSet
  Hom := MapS
  ident := idS
  mul := compS
  left := by intro X Y f; cases f; rfl
  right := by intro X Y f; cases f; rfl
  assoc := by intro V X Y Z h g f; cases h; cases g; cases f; rfl
  W := w.mem
  ids := w.ids
  closed := w.comp

end OMA.P_mo_269590

open OMA.S_mo_269590 OMA.P_mo_269590 in
/-- Cantor's theorem applied to the discrete simplicial set on the power set of all vertices. -/
theorem OMA.solution : type_of% @OMA.S_mo_269590.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I X
    refine ⟨constS ((Σ i, (X i).obj 0) → Prop), ?_⟩
    rintro i ⟨f, hf⟩
    apply Function.cantor_injective (fun s => (⟨i, f s⟩ : Σ i, (X i).obj 0))
    intro a b hab
    exact hf a b (eq_of_heq (Sigma.mk.inj hab).2)
  · intro J obj hobj I p hp
    obtain ⟨j, hj⟩ := hobj (constS ((Σ i, (obj (p i)).obj 0) → Prop))
    obtain ⟨i, rfl⟩ := hp j
    have h : (obj (p i)).obj 0 = ((Σ i, (obj (p i)).obj 0) → Prop) := by rw [hj]; rfl
    apply Function.cantor_injective
      (fun s => (⟨i, cast h.symm s⟩ : Σ i, (obj (p i)).obj 0))
    intro a b hab
    exact eq_of_heq ((cast_heq _ a).symm.trans ((Sigma.mk.inj hab).2.trans (cast_heq _ b)))
  · intro w
    exact ⟨relOf w, rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
