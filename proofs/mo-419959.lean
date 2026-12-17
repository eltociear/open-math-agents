import OMAStatements.S_mo_419959
import Mathlib.Tactic

namespace OMA.P_mo_419959
open OMA.S_mo_419959

variable {G C : Type} (M : MCGWithTwists G C)

theorem inv_mul_cancel' (a : G) : M.mul (M.inv a) a = M.one := by
    calc M.mul (M.inv a) a = M.mul (M.mul (M.inv a) a) M.one := (M.mul_one _).symm
      _ = M.mul (M.mul (M.inv a) a) (M.mul (M.inv a) (M.inv (M.inv a))) := by
          rw [M.mul_inv_cancel]
      _ = M.mul (M.inv a) (M.mul (M.mul a (M.inv a)) (M.inv (M.inv a))) := by
          simp only [M.mul_assoc]
      _ = M.one := by rw [M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

theorem inv_unique {a b : G} (h : M.mul a b = M.one) : M.inv a = b := by
  calc M.inv a = M.mul (M.inv a) M.one := (M.mul_one _).symm
    _ = M.mul (M.inv a) (M.mul a b) := by rw [h]
    _ = M.mul (M.mul (M.inv a) a) b := by rw [M.mul_assoc]
    _ = b := by rw [inv_mul_cancel', M.one_mul]

theorem inv_one : M.inv M.one = M.one := inv_unique M (M.mul_one _)

theorem inv_inv (x : G) : M.inv (M.inv x) = x := by
  exact inv_unique M (inv_mul_cancel' M x)

theorem mul_inv_rev (x y : G) : M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  apply inv_unique
  rw [M.mul_assoc, ← M.mul_assoc y, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

theorem revConj_inv (x : G) : M.revConj (M.inv x) = M.inv (M.revConj x) := by
  symm; apply inv_unique
  rw [← M.revConj_mul, M.mul_inv_cancel, M.revConj_one]

theorem pos_mul {a b : G} (ha : InPosMonoid M a) (hb : InPosMonoid M b) :
    InPosMonoid M (M.mul a b) := by
  induction ha with
  | one => rw [M.one_mul]; exact hb
  | twist_mul c _ ih => rw [M.mul_assoc]; exact InPosMonoid.twist_mul c ih

theorem neg_mul {a b : G} (ha : InNegMonoid M a) (hb : InNegMonoid M b) :
    InNegMonoid M (M.mul a b) := by
  induction ha with
  | one => rw [M.one_mul]; exact hb
  | negTwist_mul c _ ih => rw [M.mul_assoc]; exact InNegMonoid.negTwist_mul c ih

theorem pos_inv {g : G} (h : InPosMonoid M g) : InNegMonoid M (M.inv g) := by
  induction h with
  | one => rw [inv_one]; exact InNegMonoid.one
  | twist_mul c _ ih =>
    rw [mul_inv_rev]
    have : InNegMonoid M (M.inv (M.twist c)) := by
      have := InNegMonoid.negTwist_mul c (InNegMonoid.one (M := M))
      rwa [M.mul_one] at this
    exact neg_mul M ih this

theorem neg_inv {g : G} (h : InNegMonoid M g) : InPosMonoid M (M.inv g) := by
  induction h with
  | one => rw [inv_one]; exact InPosMonoid.one
  | negTwist_mul c _ ih =>
    rw [mul_inv_rev, inv_inv]
    have : InPosMonoid M (M.twist c) := by
      have := InPosMonoid.twist_mul c (InPosMonoid.one (M := M))
      rwa [M.mul_one] at this
    exact pos_mul M ih this

theorem pos_rev {g : G} (h : InPosMonoid M g) : InNegMonoid M (M.revConj g) := by
  induction h with
  | one => rw [M.revConj_one]; exact InNegMonoid.one
  | twist_mul c _ ih =>
    rw [M.revConj_mul, M.revConj_twist]
    exact InNegMonoid.negTwist_mul _ ih

theorem neg_rev {g : G} (h : InNegMonoid M g) : InPosMonoid M (M.revConj g) := by
  induction h with
  | one => rw [M.revConj_one]; exact InPosMonoid.one
  | negTwist_mul c _ ih =>
    rw [M.revConj_mul, revConj_inv, M.revConj_twist, inv_inv]
    exact InPosMonoid.twist_mul _ ih

theorem det_mul (A B : Mat2Z) : mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  unfold mat2Det mat2Mul; ring

theorem mat_eq {A B : Mat2Z} (h1 : A.a11 = B.a11) (h2 : A.a12 = B.a12) (h3 : A.a21 = B.a21)
    (h4 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp_all

def sMul (X Y : SL2Z) : SL2Z := ⟨mat2Mul X.1 Y.1, by rw [det_mul, X.2, Y.2]; rfl⟩
def sOne : SL2Z := ⟨⟨1, 0, 0, 1⟩, rfl⟩
def sInv (X : SL2Z) : SL2Z := ⟨⟨X.1.a22, -X.1.a12, -X.1.a21, X.1.a11⟩, by
  have := X.2; unfold mat2Det at *; linarith⟩
def sRev (X : SL2Z) : SL2Z := ⟨mat2Mul (mat2Mul mat2Refl X.1) mat2Refl, by
  rw [det_mul, det_mul, X.2]; rfl⟩

theorem sext {X Y : SL2Z} (h : X.1 = Y.1) : X = Y := Subtype.ext h

def sM : MCGWithTwists SL2Z Bool where
  mul := sMul
  one := sOne
  inv := sInv
  mul_assoc x y z := sext (mat_eq (by simp [sMul, mat2Mul]<;> ring) (by simp [sMul, mat2Mul]<;> ring)
    (by simp [sMul, mat2Mul]<;> ring) (by simp [sMul, mat2Mul]<;> ring))
  one_mul x := sext (mat_eq (by simp [sMul, sOne, mat2Mul]) (by simp [sMul, sOne, mat2Mul])
    (by simp [sMul, sOne, mat2Mul]) (by simp [sMul, sOne, mat2Mul]))
  mul_one x := sext (mat_eq (by simp [sMul, sOne, mat2Mul]) (by simp [sMul, sOne, mat2Mul])
    (by simp [sMul, sOne, mat2Mul]) (by simp [sMul, sOne, mat2Mul]))
  mul_inv_cancel x := by
    have h := x.2; unfold mat2Det at h
    exact sext (mat_eq (by simp [sMul, sOne, sInv, mat2Mul]<;> linarith)
      (by simp [sMul, sOne, sInv, mat2Mul]<;> ring) (by simp [sMul, sOne, sInv, mat2Mul]<;> ring)
      (by simp [sMul, sOne, sInv, mat2Mul]<;> linarith))
  twist b := if b then sl2TwistA else sl2TwistB
  revCurve := id
  revConj := sRev
  revConj_one := sext (mat_eq (by simp [sRev, sOne, mat2Mul, mat2Refl])
    (by simp [sRev, sOne, mat2Mul, mat2Refl]) (by simp [sRev, sOne, mat2Mul, mat2Refl])
    (by simp [sRev, sOne, mat2Mul, mat2Refl]))
  revConj_mul x y := sext (mat_eq (by simp [sRev, sMul, mat2Mul, mat2Refl]<;> ring)
    (by simp [sRev, sMul, mat2Mul, mat2Refl]<;> ring) (by simp [sRev, sMul, mat2Mul, mat2Refl]<;> ring)
    (by simp [sRev, sMul, mat2Mul, mat2Refl]<;> ring))
  revConj_invol x := sext (mat_eq (by simp [sRev, mat2Mul, mat2Refl])
    (by simp [sRev, mat2Mul, mat2Refl]) (by simp [sRev, mat2Mul, mat2Refl])
    (by simp [sRev, mat2Mul, mat2Refl]))
  revConj_twist c := by
    cases c <;> exact sext (mat_eq (by simp [sRev, sInv, mat2Mul, mat2Refl, sl2TwistA, sl2TwistB])
      (by simp [sRev, sInv, mat2Mul, mat2Refl, sl2TwistA, sl2TwistB])
      (by simp [sRev, sInv, mat2Mul, mat2Refl, sl2TwistA, sl2TwistB])
      (by simp [sRev, sInv, mat2Mul, mat2Refl, sl2TwistA, sl2TwistB]))
  revCurve_invol _ := rfl

theorem det3_apply (P : Mat3Z) (u v w : Vec3Z) :
    det3 (apply3 P u) (apply3 P v) (apply3 P w) = mat3Det P * det3 u v w := by
  unfold det3 apply3 mat3Det det3; ring

end OMA.P_mo_419959

open OMA.P_mo_419959 OMA.S_mo_419959 in
/-- revConj gives the monoid iso Dehn+ ≅ Dehn-, inversion the anti-iso; explicit SL2Z instance;
det3 is multiplicative so orientation reversal negates the contact volume form. -/
theorem OMA.solution : type_of% @OMA.S_mo_419959.main := by
  refine ⟨fun M => ⟨⟨fun x => ⟨M.revConj x.1, pos_rev M x.2⟩,
      fun y => ⟨M.revConj y.1, neg_rev M y.2⟩,
      fun x => Subtype.ext (M.revConj_invol _), fun y => Subtype.ext (M.revConj_invol _),
      M.revConj_one, fun x y _ => M.revConj_mul _ _⟩,
      fun g => ⟨pos_inv M, fun h => by have := neg_inv M h; rwa [inv_inv] at this⟩⟩,
    ⟨sM, rfl, rfl, ?_, rfl, fun X => rfl⟩, ?_⟩
  · exact sext (mat_eq (by simp [sM, sMul, mat2Mul, sl2TwistA, sl2TwistB])
      (by simp [sM, sMul, mat2Mul, sl2TwistA, sl2TwistB])
      (by simp [sM, sMul, mat2Mul, sl2TwistA, sl2TwistB])
      (by simp [sM, sMul, mat2Mul, sl2TwistA, sl2TwistB]))
  · intro c P hc hP u v w
    refine ⟨?_, by omega⟩
    unfold OMA.S_mo_419959.contactFormEval
    rw [det3_apply, hP]; ring
