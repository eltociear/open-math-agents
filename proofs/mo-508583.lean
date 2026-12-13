import OMAStatements.S_mo_508583
import Mathlib

/-- Take join as addition, meet as multiplication, bottom as zero and top as one; the semiring axioms are the distributive lattice laws. -/
theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  intro L _ _
  let iz : Zero L := ⟨⊥⟩
  let ia : Add L := ⟨fun a b => a ⊔ b⟩
  let io : One L := ⟨⊤⟩
  let im : Mul L := ⟨fun a b => a ⊓ b⟩
  exact ⟨{ iz, ia, io, im with
           add_assoc := fun a b c => sup_assoc a b c, zero_add := fun a => bot_sup_eq a,
           add_zero := fun a => sup_bot_eq a, add_comm := fun a b => sup_comm a b,
           left_distrib := fun a b c => inf_sup_left a b c,
           right_distrib := fun a b c => inf_sup_right a b c,
           zero_mul := fun a => bot_inf_eq a, mul_zero := fun a => inf_bot_eq a,
           mul_assoc := fun a b c => inf_assoc a b c, one_mul := fun a => top_inf_eq a,
           mul_one := fun a => inf_top_eq a, mul_comm := fun a b => inf_comm a b,
           nsmul := nsmulRec, npow := npowRec },
    fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun a => sup_idem a, fun a => inf_idem a⟩
