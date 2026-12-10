import OMAStatements.S_mo_150945
import Mathlib

open OMA.S_mo_150945 in
/-- In Lean's classical logic both OEP (Szpilrajn, `extend_partialOrder`) and the preorder extension principle (via the antisymmetrization quotient) hold outright, so every clause follows. -/
theorem OMA.solution : type_of% @OMA.S_mo_150945.main := by
  have oep : OrderExtensionPrinciple := by
    intro α r hr
    haveI : IsPartialOrder α r :=
      { refl := hr.1.1, trans := hr.1.2, antisymm := hr.2 }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
    exact ⟨s, ⟨⟨⟨fun a => hs.refl a, fun _ _ _ => hs.trans _ _ _⟩, fun _ _ => hs.antisymm _ _⟩,
      hs.total⟩, fun x y h => hrs x y h⟩
  have pep : PreorderExtensionPrinciple := by
    intro α r hr
    let P : Preorder α :=
      { le := r, le_refl := hr.1, le_trans := hr.2 }
    let Q := Antisymmetrization α (· ≤ ·)
    let rq : Q → Q → Prop := fun a b => a ≤ b
    obtain ⟨s', hs', hrs'⟩ := oep Q rq
      ⟨⟨fun a => le_refl a, fun a b c => le_trans⟩, fun a b => le_antisymm⟩
    refine ⟨fun x y => s' (toAntisymmetrization (· ≤ ·) x) (toAntisymmetrization (· ≤ ·) y),
      ⟨⟨fun x => hs'.1.1.1 _, fun x y z => hs'.1.1.2 _ _ _⟩, fun x y => hs'.2 _ _⟩,
      fun x y h => hrs' _ _ ((toAntisymmetrization_le_toAntisymmetrization_iff).mpr h),
      fun x y ⟨h1, h2⟩ => ⟨hrs' _ _ ((toAntisymmetrization_le_toAntisymmetrization_iff).mpr h1),
        fun h3 => ?_⟩⟩
    have hle := hrs' _ _ ((toAntisymmetrization_le_toAntisymmetrization_iff (α := α)).mpr h1)
    have heq := hs'.1.2 _ _ hle h3
    have : (toAntisymmetrization (· ≤ ·) y : Q) ≤ toAntisymmetrization (· ≤ ·) x := heq ▸ le_rfl
    exact h2 ((toAntisymmetrization_le_toAntisymmetrization_iff).mp this)
  refine ⟨fun _ => pep, fun _ _ => oep, ⟨fun h α r hr => h α r hr.1, fun _ => pep⟩, ?_⟩
  intro α r s t hr _ _ _ _ _ _
  exact oep α r hr
