import OMAStatements.S_mo_491111
import Mathlib

open OMA.S_mo_491111

/-!
In Lean every type carries global choice, so both sides hold. A cardinal representative of `X` is
`(Cardinal.mk X).out`. For group tables, `Nonempty (TableIso G H)` is an equivalence relation, and a
representative of the class of `G` is `Quotient.out` of that class.
-/

namespace MO491111

def isoRefl (G : GroupTable) : TableIso G G := ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩

def isoSymm {G H : GroupTable} (e : TableIso G H) : TableIso H G where
  toEquiv := e.toEquiv.symm
  map_one := by rw [Equiv.symm_apply_eq, e.map_one]
  map_mul x y := by
    rw [Equiv.symm_apply_eq, e.map_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def isoTrans {G H K : GroupTable} (e : TableIso G H) (f : TableIso H K) : TableIso G K where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_one := by simp [e.map_one, f.map_one]
  map_mul x y := by simp [e.map_mul, f.map_mul]

def isoSetoid : Setoid GroupTable where
  r G H := Nonempty (TableIso G H)
  iseqv := ⟨fun G => ⟨isoRefl G⟩, fun ⟨e⟩ => ⟨isoSymm e⟩, fun ⟨e⟩ ⟨f⟩ => ⟨isoTrans e f⟩⟩

theorem cardReps : HasCardinalReps := by
  refine ⟨fun X => (Cardinal.mk X).out, fun X => ?_, fun X Y h => ?_⟩
  · exact (Cardinal.eq.mp (Cardinal.mk_out (Cardinal.mk X))).map Equiv.symm
  · change (Cardinal.mk X).out = (Cardinal.mk Y).out
    rw [Cardinal.eq.mpr h]

theorem symReps : HasSymGroupReps := by
  refine ⟨fun G => (Quotient.mk isoSetoid G).out, fun G _ => ?_, fun G H _ _ h => ?_⟩
  · have h : isoSetoid.r (Quotient.mk isoSetoid G).out G :=
      Quotient.exact (Quotient.out_eq (Quotient.mk isoSetoid G))
    obtain ⟨e⟩ := h
    exact ⟨isoSymm e⟩
  · change (Quotient.mk isoSetoid G).out = (Quotient.mk isoSetoid H).out
    rw [Quotient.sound (s := isoSetoid) h]

end MO491111

theorem OMA.solution : type_of% @OMA.S_mo_491111.main :=
  fun _ _ => iff_of_true MO491111.cardReps MO491111.symReps
