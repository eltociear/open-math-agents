import OMAStatements.S_mo_285803
import Mathlib

namespace OMA.P_mo_285803

open OMA.S_mo_285803

theorem shuffle {R : Type} [CommRing R] (M : RMod R) (a b p q r s : M.carrier) :
    M.add (M.add a b) (M.add (M.add p q) (M.add r s)) =
      M.add (M.add (M.add a p) (M.add b s)) (M.add q r) := by
  have c1 : ∀ x y z : M.carrier, M.add x (M.add y z) = M.add y (M.add x z) := by
    intro x y z
    rw [← M.add_assoc, M.add_comm x y, M.add_assoc]
  simp only [M.add_assoc, M.add_comm, c1]

theorem zero_zero {R : Type} [CommRing R] (M : RMod R) : M.add M.zero M.zero = M.zero :=
  M.zero_add _

abbrev intMod : RMod Int where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul

def exA : DGAlg Int where
  even := intMod
  odd := intMod
  one := (1 : Int)
  mulEE := fun (a b : Int) => a * b
  mulEO := fun (a b : Int) => a * b
  mulOE := fun (a b : Int) => a * b
  mulOO := fun _ _ => (0 : Int)
  dE := fun _ => (0 : Int)
  dO := fun _ => (0 : Int)
  mulEE_assoc := fun (a b c : Int) => mul_assoc a b c
  mulEO_assoc := fun (a b c : Int) => mul_assoc a b c
  mulOE_assoc := fun (a b c : Int) => mul_assoc a b c
  mulOO_assoc_L := fun _ _ _ => rfl
  mulOO_assoc_R := fun (a _ c : Int) => by
    show (0 : Int) * c = a * 0
    simp
  one_mulE := fun (a : Int) => one_mul a
  one_mulO := fun (a : Int) => one_mul a
  mulE_one := fun (a : Int) => mul_one a
  mulO_one := fun (a : Int) => mul_one a
  dE_lin := ⟨fun _ _ => by show (0 : Int) = 0 + 0; simp, fun (r : Int) _ => by show (0 : Int) = r * 0; simp⟩
  dO_lin := ⟨fun _ _ => by show (0 : Int) = 0 + 0; simp, fun (r : Int) _ => by show (0 : Int) = r * 0; simp⟩
  d_sq_E := fun _ => rfl
  d_sq_O := fun _ => rfl
  mulEE_add_L := fun (a1 a2 b : Int) => add_mul a1 a2 b
  mulEE_add_R := fun (a b1 b2 : Int) => mul_add a b1 b2
  mulOO_add_L := fun _ _ _ => by show (0 : Int) = 0 + 0; simp
  mulOO_add_R := fun _ _ _ => by show (0 : Int) = 0 + 0; simp
  mulEO_add_L := fun (a1 a2 b : Int) => add_mul a1 a2 b
  mulEO_add_R := fun (a b1 b2 : Int) => mul_add a b1 b2
  mulOE_add_L := fun (a1 a2 b : Int) => add_mul a1 a2 b
  mulOE_add_R := fun (a b1 b2 : Int) => mul_add a b1 b2
  d_leibniz_EE := fun (a b : Int) => by show (0 : Int) = 0 * b + a * 0; simp
  d_leibniz_EO := fun (a : Int) _ => by show (0 : Int) = 0 + a * 0; simp
  d_leibniz_OE := fun _ (b : Int) => by show (0 : Int) = 0 * b + -0; simp
  d_leibniz_OO := fun (a b : Int) => by show (0 : Int) = 0 * b + -(a * 0); simp

theorem part3 (ε : Mat2 → Int)
    (hadd : ∀ X Y, ε (mat2Add X Y) = ε X + ε Y)
    (hmul : ∀ X Y, ε (mat2Mul X Y) = ε X * ε Y) : ε mat2One ≠ 1 := by
  intro h1
  have a1 : mat2Add ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩ = mat2One := by
    simp [mat2Add, mat2One]
  have a2 : mat2Mul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨1, 0, 0, 0⟩ := by
    simp [mat2Mul]
  have a3 : mat2Mul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
    simp [mat2Mul]
  have e1 := hadd ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩
  have e2 := hmul ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  have e3 := hmul ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩
  rw [a1, h1] at e1
  rw [a2] at e2
  rw [a3] at e3
  have e4 : ε ⟨1, 0, 0, 0⟩ = ε ⟨0, 0, 0, 1⟩ := by rw [e2, e3, mul_comm]
  omega

theorem part4 (R : Type) [CommRing R] (A : DGAlg R) (φ1 φ2 : A.odd.carrier)
    (h1 : IsMC A φ1) (h2 : IsMC A φ2)
    (h3 : A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero) :
    IsMC A (A.odd.add φ1 φ2) := by
  unfold IsMC at *
  rw [A.dO_lin.1, A.mulOO_add_L, A.mulOO_add_R, A.mulOO_add_R, shuffle, h1, h2, h3,
    zero_zero, zero_zero]

end OMA.P_mo_285803

open OMA.S_mo_285803 OMA.P_mo_285803 in
theorem OMA.solution : type_of% @OMA.S_mo_285803.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ O h
    refine ⟨fun n => ⟨(O.counit_lin n).1, (O.counit_lin n).2⟩, O.counit_id, ?_⟩
    intro m n μ ν
    exact h μ ν
  · intro R _ O E1 E2 α1 α2 m1 m2 n μ f1 f2 f1a f1s f2a f2s
    constructor
    · refine O.delta_counit_right μ (fun x => f1 (α1 x)) ?_ ?_
      · intro a b
        exact (congrArg f1 ((m1.1 n).1 a b)).trans (f1a _ _)
      · intro r a
        exact (congrArg f1 ((m1.1 n).2 r a)).trans (f1s _ _)
    · refine O.delta_counit_left μ (fun x => f2 (α2 x)) ?_ ?_
      · intro a b
        exact (congrArg f2 ((m2.1 n).1 a b)).trans (f2a _ _)
      · intro r a
        exact (congrArg f2 ((m2.1 n).2 r a)).trans (f2s _ _)
  · exact part3
  · exact part4
  · refine ⟨exA, (1 : Int), (1 : Int), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (1 : Int) ≠ 0
      decide
    · show (1 : Int) ≠ 0
      decide
    · show (1 : Int) + 1 ≠ 0
      decide
    · show (0 : Int) + 0 = 0
      rfl
    · show (0 : Int) + 0 = 0
      rfl
    · show (0 : Int) + 0 = 0
      rfl
    · show (0 : Int) + 0 = 0
      rfl
