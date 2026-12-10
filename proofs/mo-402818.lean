import OMAStatements.S_mo_402818
import Mathlib

namespace OMA.Sol402818

open OMA.S_mo_402818

def idIso (C : SmallCat) (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

def symmIso {C : SmallCat} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def transIso {C : SmallCat} {X Y Z : C.Obj} (e1 : CatIso C X Y) (e2 : CatIso C Y Z) :
    CatIso C X Z where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.hom e2.inv e1.inv, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e1.inv e1.hom e2.hom, e1.inv_hom, C.id_comp, e2.inv_hom]

def opIso {C : SmallCat} (M : SymMonStructure C) {X1 Y1 X2 Y2 : C.Obj}
    (e1 : CatIso C X1 Y1) (e2 : CatIso C X2 Y2) : CatIso C (M.op X1 X2) (M.op Y1 Y2) where
  hom := M.opHom e1.hom e2.hom
  inv := M.opHom e1.inv e2.inv
  hom_inv := by rw [← M.opHom_comp, e1.hom_inv, e2.hom_inv, M.opHom_id]
  inv_hom := by rw [← M.opHom_comp, e1.inv_hom, e2.inv_hom, M.opHom_id]

def isoOfEq (C : SmallCat) {X Y : C.Obj} (h : X = Y) : CatIso C X Y :=
  h ▸ idIso C X

theorem part1a (S : SymMonWithZero) (hG : IsGroupoid S.C) (X : S.C.Obj) :
    AreIso S.C X S.zero := by
  obtain ⟨f, -, -⟩ := S.isZero.2 X
  obtain ⟨g, h1, h2⟩ := hG f
  exact ⟨⟨f, g, h1, h2⟩⟩

/-! A two-object category with a zero object and one nonzero object. -/

abbrev PC : SmallCat where
  Obj := Bool
  Hom := fun X Y => {b : Bool // b = true → X = true ∧ Y = true}
  id := fun X => ⟨X, fun h => ⟨h, h⟩⟩
  comp := fun f g => ⟨f.val && g.val, fun h => by
    have h' := Bool.and_eq_true_iff.mp h
    exact ⟨(f.property h'.1).1, (g.property h'.2).2⟩⟩
  id_comp := by
    intro X Y f
    apply Subtype.ext
    rcases f with ⟨b, hb⟩
    change (X && b) = b
    cases b
    · simp
    · simp [(hb rfl).1]
  comp_id := by
    intro X Y f
    apply Subtype.ext
    rcases f with ⟨b, hb⟩
    change (b && Y) = b
    cases b
    · simp
    · simp [(hb rfl).2]
  comp_assoc := by
    intro W X Y Z f g h
    apply Subtype.ext
    exact Bool.and_assoc _ _ _

theorem and4 : ∀ a b c d : Bool, ((a && b) && (c && d)) = ((a && c) && (b && d)) := by decide

abbrev PM : SymMonStructure PC where
  op := fun X Y => (X && Y)
  opHom := fun f g => ⟨f.val && g.val, fun h => by
    have h' := Bool.and_eq_true_iff.mp h
    have hf := f.property h'.1
    have hg := g.property h'.2
    simp [hf.1, hf.2, hg.1, hg.2]⟩
  opHom_id := fun _ _ => rfl
  opHom_comp := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ g₁ f₂ g₂
    apply Subtype.ext
    exact and4 _ _ _ _
  unit := true
  assoc := fun X Y Z => isoOfEq PC (Bool.and_assoc X Y Z)
  leftUnit := fun X => isoOfEq PC (Bool.true_and X)
  rightUnit := fun X => isoOfEq PC (Bool.and_true X)
  braid := fun X Y => isoOfEq PC (Bool.and_comm X Y)

theorem pc_hom_false (X Y : Bool) (h : X = false ∨ Y = false) (f : PC.Hom X Y) :
    f.val = false := by
  rcases f with ⟨b, hb⟩
  cases b
  · rfl
  · exfalso
    have := hb rfl
    rcases h with h | h
    · rw [h] at this; exact absurd this.1 (by decide)
    · rw [h] at this; exact absurd this.2 (by decide)

abbrev PS : SymMonWithZero where
  C := PC
  M := PM
  zero := false
  isZero := by
    constructor
    · intro X
      refine ⟨⟨false, fun h => absurd h (by decide)⟩, trivial, fun y _ => ?_⟩
      apply Subtype.ext
      exact pc_hom_false _ _ (Or.inl rfl) y
    · intro X
      refine ⟨⟨false, fun h => absurd h (by decide)⟩, trivial, fun y _ => ?_⟩
      apply Subtype.ext
      exact pc_hom_false _ _ (Or.inr rfl) y
  absorbLeft := fun X => isoOfEq PC (Bool.false_and X)
  absorbRight := fun X => isoOfEq PC (Bool.and_false X)

theorem part1b : ∃ S : SymMonWithZero, ∃ X : S.C.Obj, ¬ AreIso S.C X S.zero := by
  refine ⟨PS, true, ?_⟩
  rintro ⟨e⟩
  have h1 : e.hom.val = false := pc_hom_false _ _ (Or.inr rfl) e.hom
  have h2 := congrArg Subtype.val e.hom_inv
  change (e.hom.val && e.inv.val) = true at h2
  rw [h1, Bool.false_and] at h2
  exact absurd h2 (by decide)

theorem part2 (R : RigCategory) :
    (∀ X, AreIso R.C X X) ∧
    (∀ {X Y}, AreIso R.C X Y → AreIso R.C Y X) ∧
    (∀ {X Y Z}, AreIso R.C X Y → AreIso R.C Y Z → AreIso R.C X Z) ∧
    (∀ {X₁ Y₁ X₂ Y₂}, AreIso R.C X₁ Y₁ → AreIso R.C X₂ Y₂ →
      AreIso R.C (R.addM.op X₁ X₂) (R.addM.op Y₁ Y₂) ∧
      AreIso R.C (R.mulM.op X₁ X₂) (R.mulM.op Y₁ Y₂)) ∧
    (∀ A B C', AreIso R.C (R.addM.op (R.addM.op A B) C') (R.addM.op A (R.addM.op B C'))) ∧
    (∀ A B, AreIso R.C (R.addM.op A B) (R.addM.op B A)) ∧
    (∀ A, AreIso R.C (R.addM.op R.addM.unit A) A) ∧
    (∀ A B C', AreIso R.C (R.mulM.op (R.mulM.op A B) C') (R.mulM.op A (R.mulM.op B C'))) ∧
    (∀ A B, AreIso R.C (R.mulM.op A B) (R.mulM.op B A)) ∧
    (∀ A, AreIso R.C (R.mulM.op R.mulM.unit A) A) ∧
    (∀ A B C', AreIso R.C (R.mulM.op A (R.addM.op B C'))
      (R.addM.op (R.mulM.op A B) (R.mulM.op A C'))) ∧
    (∀ A, AreIso R.C (R.mulM.op R.addM.unit A) R.addM.unit) := by
  refine ⟨fun X => ⟨idIso R.C X⟩, ?_, ?_, ?_, fun A B C' => ⟨R.addM.assoc A B C'⟩,
    fun A B => ⟨R.addM.braid A B⟩, fun A => ⟨R.addM.leftUnit A⟩,
    fun A B C' => ⟨R.mulM.assoc A B C'⟩, fun A B => ⟨R.mulM.braid A B⟩,
    fun A => ⟨R.mulM.leftUnit A⟩, fun A B C' => ⟨R.distLeft A B C'⟩,
    fun A => ⟨R.absorbLeft A⟩⟩
  · rintro X Y ⟨e⟩
    exact ⟨symmIso e⟩
  · rintro X Y Z ⟨e1⟩ ⟨e2⟩
    exact ⟨transIso e1 e2⟩
  · rintro X₁ Y₁ X₂ Y₂ ⟨e1⟩ ⟨e2⟩
    exact ⟨⟨opIso R.addM e1 e2⟩, ⟨opIso R.mulM e1 e2⟩⟩

/-! Discrete categories. -/

abbrev Disc (α : Type) : SmallCat where
  Obj := α
  Hom := fun X Y => PLift (X = Y)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

abbrev discSym {α : Type} (op : α → α → α) (unit : α)
    (hassoc : ∀ X Y Z, op (op X Y) Z = op X (op Y Z))
    (hlu : ∀ X, op unit X = X) (hru : ∀ X, op X unit = X)
    (hcomm : ∀ X Y, op X Y = op Y X) : SymMonStructure (Disc α) where
  op := op
  opHom := fun f g => ⟨congrArg₂ op f.down g.down⟩
  opHom_id := fun _ _ => rfl
  opHom_comp := fun _ _ _ _ => rfl
  unit := unit
  assoc := fun X Y Z => isoOfEq (Disc α) (hassoc X Y Z)
  leftUnit := fun X => isoOfEq (Disc α) (hlu X)
  rightUnit := fun X => isoOfEq (Disc α) (hru X)
  braid := fun X Y => isoOfEq (Disc α) (hcomm X Y)

theorem disc_eq {α : Type} {X Y : α} (h : AreIso (Disc α) X Y) : X = Y := by
  obtain ⟨e⟩ := h
  exact e.hom.down

abbrev xorRig : RigCategory where
  C := Disc Bool
  addM := discSym xor false (by decide) (by decide) (by decide) (by decide)
  mulM := discSym and true (by decide) (by decide) (by decide) (by decide)
  distLeft := fun A B C' => isoOfEq (Disc Bool) (by revert A B C'; decide)
  distRight := fun A B C' => isoOfEq (Disc Bool) (by revert A B C'; decide)
  absorbLeft := fun A => isoOfEq (Disc Bool) (by revert A; decide)
  absorbRight := fun A => isoOfEq (Disc Bool) (by revert A; decide)

abbrev xorRing : RingCategory where
  toRigCategory := xorRig
  neg := fun A => A
  add_neg := fun A => isoOfEq (Disc Bool) (by revert A; decide)

abbrev orRig : RigCategory where
  C := Disc Bool
  addM := discSym or false (by decide) (by decide) (by decide) (by decide)
  mulM := discSym and true (by decide) (by decide) (by decide) (by decide)
  distLeft := fun A B C' => isoOfEq (Disc Bool) (by revert A B C'; decide)
  distRight := fun A B C' => isoOfEq (Disc Bool) (by revert A B C'; decide)
  absorbLeft := fun A => isoOfEq (Disc Bool) (by revert A; decide)
  absorbRight := fun A => isoOfEq (Disc Bool) (by revert A; decide)

theorem part3b : ∃ R : RingCategory, ∃ X : R.C.Obj, ¬ AreIso R.C X R.addM.unit := by
  refine ⟨xorRing, true, fun h => ?_⟩
  have h1 : true = false := disc_eq h
  exact absurd h1 (by decide)

theorem part3c : ∃ R : RigCategory, ∃ X : R.C.Obj,
    ¬ AreIso R.C X R.addM.unit ∧ ∀ Y : R.C.Obj, ¬ AreIso R.C (R.addM.op X Y) R.addM.unit := by
  refine ⟨orRig, true, fun h => ?_, fun Y h => ?_⟩
  · have h1 : true = false := disc_eq h
    exact absurd h1 (by decide)
  · have h1 : (true || Y) = false := disc_eq h
    rw [Bool.true_or] at h1
    exact absurd h1 (by decide)

end OMA.Sol402818

theorem OMA.solution : type_of% @OMA.S_mo_402818.main :=
  ⟨OMA.Sol402818.part1a, OMA.Sol402818.part1b, OMA.Sol402818.part2,
    fun R A => ⟨R.add_neg A⟩, OMA.Sol402818.part3b, OMA.Sol402818.part3c⟩
