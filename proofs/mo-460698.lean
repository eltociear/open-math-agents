import OMAStatements.S_mo_460698
import Mathlib

namespace OMA.P_mo_460698
open OMA.S_mo_460698

theorem unit_zero (C : MonoidalZeroCat) (E : E1Ring C) (Y : C.Obj)
    (h : C.tensorMor E.unit (C.id Y) = C.zero _ _) : IsZeroObj C (C.tensor E.carrier Y) := by
  have h1 : C.tensorMor (C.tensorMor (C.id E.carrier) E.unit) (C.id Y) = C.zero _ _ := by
    have := C.assoc_nat (C.id E.carrier) E.unit (C.id Y)
    rw [h, C.tensorMor_zero_right, C.zero_comp] at this
    have e := congrArg (C.comp (C.assocInv _ _ _)) this
    rw [← C.comp_assoc, C.assoc_inv_left, C.id_comp, C.comp_zero] at e
    exact e
  unfold IsZeroObj
  have : C.id (C.tensor E.carrier Y) = C.comp (C.tensorMor E.mul (C.id Y))
      (C.comp (C.tensorMor (C.tensorMor (C.id E.carrier) E.unit) (C.id Y))
        (C.tensorMor (C.rightUnitorInv E.carrier) (C.id Y))) := by
    rw [C.tensorMor_comp, C.tensorMor_comp, ← C.comp_assoc, E.mul_unit_right,
      C.rightUnitor_inv, C.id_comp, C.id_comp, C.tensorMor_id]
  rw [this, h1, C.zero_comp, C.comp_zero]

theorem tc' (C : MonoidalZeroCat) {X₁ Y₁ Z₁ X₂ Y₂ Z₂ W : C.Obj}
    (g₁ : C.Hom Y₁ Z₁) (f₁ : C.Hom X₁ Y₁) (g₂ : C.Hom Y₂ Z₂) (f₂ : C.Hom X₂ Y₂)
    (h : C.Hom W (C.tensor X₁ X₂)) :
    C.comp (C.tensorMor g₁ g₂) (C.comp (C.tensorMor f₁ f₂) h) =
      C.comp (C.tensorMor (C.comp g₁ f₁) (C.comp g₂ f₂)) h := by
  rw [← C.comp_assoc, C.tensorMor_comp]

theorem finish (C : MonoidalZeroCat) (E : E1Ring C) {W : C.Obj} (k : C.Hom W E.carrier) :
    C.comp E.mul (C.comp (C.tensorMor E.unit k) (C.leftUnitorInv W)) = k := by
  have : C.tensorMor E.unit k = C.comp (C.tensorMor E.unit (C.id E.carrier))
      (C.tensorMor (C.id C.unit) k) := by
    rw [C.tensorMor_comp, C.comp_id, C.id_comp]
  rw [this, C.comp_assoc, ← C.comp_assoc E.mul, E.mul_unit_left, ← C.comp_assoc (C.leftUnitor _),
    ← C.leftUnitor_nat, C.comp_assoc, C.leftUnitor_inv, C.comp_id]

theorem stage_unit (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) :
    ∀ n, C.comp (jamesStageMap C J n) (mapPow C Xx n) = J.ring.unit := by
  intro n
  induction n with
  | zero =>
    show C.comp (C.comp J.ring.unit (C.id C.unit)) (C.id C.unit) = J.ring.unit
    rw [C.comp_id, C.comp_id]
  | succ n ih =>
    simp only [jamesStageMap] at ih
    show C.comp (C.comp (C.comp J.ring.mul (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n)))
      (C.tensorMor J.inc (tensorMorPow C J.inc n)))
      (C.comp (C.tensorMor Xx.unitMap (mapPow C Xx n)) (C.leftUnitorInv C.unit)) = J.ring.unit
    simp only [C.comp_assoc]
    rw [tc', tc', ih, C.id_comp, J.inc_unit, finish]

theorem coface_zero (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (n : Nat) :
    C.comp (jamesStageMap C J (n + 1)) (cofaceMap C Xx n ⟨0, Nat.succ_pos n⟩) = jamesStageMap C J n := by
  simp only [jamesStageMap, cofaceMap]
  show C.comp (C.comp (C.comp J.ring.mul (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n)))
      (C.tensorMor J.inc (tensorMorPow C J.inc n)))
      (C.comp (C.tensorMor Xx.unitMap (C.id (tensorPow C Xx.carrier n)))
        (C.leftUnitorInv (tensorPow C Xx.carrier n))) = C.comp (mulPow C J.ring n) (tensorMorPow C J.inc n)
  simp only [C.comp_assoc]
  rw [tc', tc', C.id_comp, J.inc_unit, C.comp_id, finish]

theorem part1 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      C.comp (jamesStageMap C J (n + 1)) (cofaceMap C Xx n i) = jamesStageMap C J n := by
  intro n
  induction n with
  | zero =>
    intro i
    match i with
    | ⟨0, _⟩ => exact coface_zero C Xx J 0
  | succ n ih =>
    intro i
    obtain ⟨_ | i, hi⟩ := i
    · exact coface_zero C Xx J (n + 1)
    · have h := ih ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      simp only [jamesStageMap] at h
      simp only [jamesStageMap, cofaceMap]
      show C.comp (C.comp (C.comp J.ring.mul (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring (n + 1))))
        (C.tensorMor J.inc (tensorMorPow C J.inc (n + 1))))
        (C.tensorMor (C.id Xx.carrier) (cofaceMap C Xx n ⟨i, Nat.lt_of_succ_lt_succ hi⟩)) =
        C.comp (C.comp J.ring.mul (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n)))
          (C.tensorMor J.inc (tensorMorPow C J.inc n))
      simp only [C.comp_assoc]
      rw [C.tensorMor_comp, C.tensorMor_comp, ← C.comp_assoc (mulPow C J.ring (n + 1)), h,
        C.comp_id, C.id_comp, C.tensorMor_comp, C.id_comp]

theorem part3 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (E : E1Ring C)
    (Y : C.Obj) (hr : RetractsAt C Xx E) (hJ : IsZeroObj C (C.tensor J.ring.carrier Y)) :
    IsZeroObj C (C.tensor E.carrier Y) := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨g, _⟩ := J.extend E r hr
  apply unit_zero
  have e : C.tensorMor J.ring.unit (C.id Y) = C.zero _ _ := by
    rw [← C.id_comp (C.tensorMor J.ring.unit (C.id Y)), hJ, C.zero_comp]
  rw [← g.map_unit, ← C.comp_id (C.id Y), ← C.tensorMor_comp, e, C.comp_zero]

theorem part2 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (Y : C.Obj)
    (h : SmashNilpotent C Xx Y) : IsZeroObj C (C.tensor J.ring.carrier Y) := by
  obtain ⟨n, hn⟩ := h
  apply unit_zero
  rw [← stage_unit C Xx J n, ← C.comp_id (C.id Y), ← C.tensorMor_comp, hn, C.comp_zero]


/-! Concrete category: objects `Bool` (`false` is a zero object), homs `ZMod 4`. -/

def Hm (X Y : Bool) : Type := {m : ZMod 4 // (X && Y) = false → m = 0}

theorem hz {X Y : Bool} (f : Hm X Y) (h : (X && Y) = false) : f.1 = 0 := f.2 h

def hid (X : Bool) : Hm X X := ⟨if X then 1 else 0, by cases X <;> simp⟩

def hcomp {X Y Z : Bool} (g : Hm Y Z) (f : Hm X Y) : Hm X Z :=
  ⟨g.1 * f.1, by
    intro h
    cases X
    · rw [hz f (by simp), mul_zero]
    · cases Z
      · rw [hz g (by simp), zero_mul]
      · simp at h⟩

def hzero (X Y : Bool) : Hm X Y := ⟨0, fun _ => rfl⟩

def htens {X₁ Y₁ X₂ Y₂ : Bool} (f : Hm X₁ Y₁) (g : Hm X₂ Y₂) : Hm (X₁ && X₂) (Y₁ && Y₂) :=
  ⟨f.1 * g.1, by
    intro h
    by_cases h1 : (X₁ && Y₁) = false
    · rw [hz f h1, zero_mul]
    · by_cases h2 : (X₂ && Y₂) = false
      · rw [hz g h2, mul_zero]
      · exfalso
        cases X₁ <;> cases Y₁ <;> cases X₂ <;> cases Y₂ <;> simp_all⟩

def hassoc (X Y Z : Bool) : Hm ((X && Y) && Z) (X && (Y && Z)) :=
  ⟨if X && Y && Z then 1 else 0, by cases X <;> cases Y <;> cases Z <;> simp⟩

def hassocInv (X Y Z : Bool) : Hm (X && (Y && Z)) ((X && Y) && Z) :=
  ⟨if X && Y && Z then 1 else 0, by cases X <;> cases Y <;> cases Z <;> simp⟩

def hru (X : Bool) : Hm (X && true) X := ⟨if X then 1 else 0, by cases X <;> simp⟩
def hruInv (X : Bool) : Hm X (X && true) := ⟨if X then 1 else 0, by cases X <;> simp⟩

theorem hext {X Y : Bool} {f g : Hm X Y} (h : f.1 = g.1) : f = g := Subtype.ext h

theorem zv {X Y : Bool} (f : Hm X Y) : (X = false ∨ Y = false) → f.1 = 0 := by
  intro h; apply hz f; rcases h with rfl | rfl <;> simp

def Cat4 : MonoidalZeroCat where
  Obj := Bool
  Hom := Hm
  id := hid
  comp := hcomp
  id_comp := by
    intro X Y f; apply hext; cases Y
    · simp [hcomp, hid, zv f (Or.inr rfl)]
    · simp [hcomp, hid]
  comp_id := by
    intro X Y f; apply hext; cases X
    · simp [hcomp, hid, zv f (Or.inl rfl)]
    · simp [hcomp, hid]
  comp_assoc := by intro W X Y Z h g f; apply hext; simp [hcomp, mul_assoc]
  zero := hzero
  zero_comp := by intro X Y Z f; apply hext; simp [hcomp, hzero]
  comp_zero := by intro X Y Z g; apply hext; simp [hcomp, hzero]
  unit := true
  tensor := fun X Y => X && Y
  tensorMor := htens
  tensorMor_id := by intro X Y; apply hext; cases X <;> cases Y <;> simp [htens, hid]
  tensorMor_comp := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ g₁ f₁ g₂ f₂; apply hext; simp only [hcomp, htens]; ring
  tensorMor_zero_left := by intro X₁ Y₁ X₂ Y₂ f₂; apply hext; simp [htens, hzero]
  tensorMor_zero_right := by intro X₁ Y₁ X₂ Y₂ f₁; apply hext; simp [htens, hzero]
  leftUnitor := hid
  leftUnitorInv := hid
  leftUnitor_inv := by intro X; apply hext; cases X <;> simp [hcomp, hid]
  leftUnitor_nat := by
    intro X Y f; apply hext
    have a := zv f
    cases X <;> cases Y <;> simp_all [hcomp, hid, htens]
  rightUnitor := hru
  rightUnitorInv := hruInv
  rightUnitor_inv := by intro X; apply hext; cases X <;> simp [hcomp, hid, hru, hruInv]
  assoc := hassoc
  assocInv := hassocInv
  assoc_inv_left := by
    intro X Y Z; apply hext; cases X <;> cases Y <;> cases Z <;> simp [hcomp, hid, hassoc, hassocInv]
  assoc_nat := by
    intro X₁ Y₁ X₂ Y₂ X₃ Y₃ f₁ f₂ f₃; apply hext
    simp only [hcomp, htens, hassoc]
    by_cases e1 : f₁.1 = 0
    · simp [e1]
    by_cases e2 : f₂.1 = 0
    · simp [e2]
    by_cases e3 : f₃.1 = 0
    · simp [e3]
    have t1 : X₁ = true := by cases X₁; exact absurd (zv f₁ (Or.inl rfl)) e1; rfl
    have t2 : Y₁ = true := by cases Y₁; exact absurd (zv f₁ (Or.inr rfl)) e1; rfl
    have t3 : X₂ = true := by cases X₂; exact absurd (zv f₂ (Or.inl rfl)) e2; rfl
    have t4 : Y₂ = true := by cases Y₂; exact absurd (zv f₂ (Or.inr rfl)) e2; rfl
    have t5 : X₃ = true := by cases X₃; exact absurd (zv f₃ (Or.inl rfl)) e3; rfl
    have t6 : Y₃ = true := by cases Y₃; exact absurd (zv f₃ (Or.inr rfl)) e3; rfl
    subst t1 t2 t3 t4 t5 t6
    simp only [Bool.and_self, if_true]
    ring

theorem toFalse {X : Bool} (f g : Hm X false) : f = g :=
  hext (by rw [zv f (Or.inr rfl), zv g (Or.inr rfl)])

def Etrue : E1Ring Cat4 where
  carrier := (true : Bool)
  unit := (⟨1, by simp⟩ : Hm true true)
  mul := (⟨1, by simp⟩ : Hm true true)
  mul_unit_left := hext (by decide)
  mul_unit_right := hext (by decide)
  mul_assoc := hext (by decide)

def Efalse : E1Ring Cat4 where
  carrier := (false : Bool)
  unit := (⟨0, fun _ => rfl⟩ : Hm true false)
  mul := (⟨0, fun _ => rfl⟩ : Hm false false)
  mul_unit_left := toFalse _ _
  mul_unit_right := toFalse _ _
  mul_assoc := toFalse _ _

def Xnil : E0Ring Cat4 := ⟨(true : Bool), (⟨2, by simp⟩ : Hm true true)⟩
def Xnon : E0Ring Cat4 := ⟨(true : Bool), (⟨1, by simp⟩ : Hm true true)⟩

theorem mapPow_val (x : ZMod 4) (hx : (true && true) = false → x = 0) :
    ∀ n, (mapPow Cat4 ⟨(true : Bool), (⟨x, hx⟩ : Hm true true)⟩ n).1 = x ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show x * (mapPow Cat4 ⟨(true : Bool), (⟨x, hx⟩ : Hm true true)⟩ n).1 * (if true then 1 else 0) = x ^ (n + 1)
    rw [ih]; simp [pow_succ]; ring

theorem tensorPow_true : ∀ n, tensorPow Cat4 true n = true := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => show (true && tensorPow Cat4 true n) = true; rw [ih]; rfl

def JnilF : FreeE1Ring Cat4 Xnil where
  ring := Efalse
  inc := (⟨0, fun _ => rfl⟩ : Hm true false)
  inc_unit := toFalse _ _
  extend := fun E f hf => by
    rcases E with ⟨c, u, m, h1, h2, h3⟩
    cases c
    · exact ⟨⟨(⟨0, fun _ => rfl⟩ : Hm _ false), toFalse _ _, toFalse _ _⟩, toFalse _ _⟩
    · exfalso
      have e1 := congrArg Subtype.val hf
      have e2 := congrArg Subtype.val h1
      change f.1 * 2 = u.1 at e1
      change m.1 * (u.1 * (if true then 1 else 0)) = (if true then 1 else 0) at e2
      revert e1 e2
      generalize f.1 = a
      generalize u.1 = b
      generalize m.1 = c
      revert a b c
      decide

def JnonF : FreeE1Ring Cat4 Xnon where
  ring := Etrue
  inc := (⟨1, by simp⟩ : Hm true true)
  inc_unit := hext (by decide)
  extend := fun E f hf => by
    rcases E with ⟨c, u, m, h1, h2, h3⟩
    cases c
    · exact ⟨⟨(⟨0, fun _ => rfl⟩ : Hm _ false), toFalse _ _, toFalse _ _⟩, toFalse _ _⟩
    · have e1 := congrArg Subtype.val hf
      have e2 := congrArg Subtype.val h1
      change f.1 * 1 = u.1 at e1
      change m.1 * (u.1 * (if true then 1 else 0)) = (if true then 1 else 0) at e2
      refine ⟨⟨f, hext ?_, hext ?_⟩, hext ?_⟩
      · exact e1
      · change f.1 * 1 = m.1 * (f.1 * f.1)
        revert e1 e2
        generalize f.1 = a
        generalize u.1 = b
        generalize m.1 = c
        revert a b c
        decide
      · change f.1 * 1 = f.1
        rw [mul_one]

end OMA.P_mo_460698

open OMA.S_mo_460698 OMA.P_mo_460698 in
/-- Unit-killing argument for J ⊗ Y plus a Bool-object category over ZMod 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_460698.main := by
  refine ⟨part1, part2, part3, ?_, ?_⟩
  · intro C Xx J Y hD
    refine ⟨fun hz => hD.detect Xx (fun α hα hr => hα (part3 C Xx J _ Y hr hz)), part2 C Xx J Y⟩
  · refine ⟨Cat4, true, Xnil, Xnon, ⟨⟨Unit, fun _ => Etrue, ?_⟩⟩, ?_, ?_, ⟨JnilF, rfl⟩, ?_, ⟨JnonF, ?_⟩⟩
    · intro Xx hdet
      rcases Xx with ⟨c, x⟩
      cases c
      · exact ⟨1, hext (zv _ (Or.inr rfl))⟩
      · obtain ⟨a, ha⟩ := x
        have hnz : ¬ IsZeroObj Cat4 (Cat4.tensor Etrue.carrier true) := by
          intro h; have := congrArg Subtype.val h; exact absurd this (by decide)
        have hnr := hdet () hnz
        have key : ∀ r : ZMod 4, r * a ≠ 1 := by
          intro r hr
          exact hnr ⟨(⟨r, fun h => absurd h (by decide)⟩ : Hm true true), hext hr⟩
        refine ⟨2, hext ?_⟩
        change (mapPow Cat4 ⟨true, ⟨a, ha⟩⟩ 2).1 * (if true then 1 else 0) = 0
        refine (congrArg (· * _) (mapPow_val a ha 2)).trans ?_
        clear hdet hnr hnz ha
        rw [if_pos rfl, mul_one]
        revert key
        generalize a = b
        revert b
        decide
    · intro h
      have := congrArg Subtype.val h
      change (mapPow Cat4 Xnil 1).1 * (if true then 1 else 0) = 0 at this
      rw [Xnil, mapPow_val] at this
      exact absurd this (by decide)
    · apply hext
      change (mapPow Cat4 Xnil 2).1 * (if true then 1 else 0) = 0
      rw [Xnil, mapPow_val]
      decide
    · rintro ⟨n, hn⟩
      have := congrArg Subtype.val hn
      change (mapPow Cat4 Xnon n).1 * (if true then 1 else 0) = 0 at this
      rw [Xnon, mapPow_val] at this
      simp at this
      exact absurd this (by decide)
    · intro h; have := congrArg Subtype.val h; exact absurd this (by decide)
