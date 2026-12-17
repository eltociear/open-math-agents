import OMAStatements.S_mo_431086
import Mathlib

namespace OMA.P_mo_431086
open OMA.S_mo_431086

theorem Bsubl {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (a b c : V) :
    F.B (a - b) c = F.B a c - F.B b c :=
  map_sub (AddMonoidHom.mk' (fun x => F.B x c) (fun p q => F.B_add_left p q c)) a b

theorem Bsubr {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (a b c : V) :
    F.B a (b - c) = F.B a b - F.B a c :=
  map_sub (AddMonoidHom.mk' (fun x => F.B a x) (fun p q => F.B_add_right a p q)) b c

theorem Bnegr {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (a b : V) :
    F.B a (-b) = -F.B a b :=
  map_neg (AddMonoidHom.mk' (fun x => F.B a x) (fun p q => F.B_add_right a p q)) b

theorem negl {R L : Type} [CommRing R] [AddCommGroup L] [Module R L] (A : LieAlg R L)
    (a b : L) : A.bracket (-a) b = -A.bracket a b :=
  map_neg (AddMonoidHom.mk' (fun x => A.bracket x b) (fun p q => A.add_left p q b)) a

theorem negr {R L : Type} [CommRing R] [AddCommGroup L] [Module R L] (A : LieAlg R L)
    (a b : L) : A.bracket a (-b) = -A.bracket a b :=
  map_neg (AddMonoidHom.mk' (fun x => A.bracket a x) (fun p q => A.add_right a p q)) b

theorem skew {R L : Type} [CommRing R] [AddCommGroup L] [Module R L] (A : LieAlg R L)
    (a b : L) : A.bracket b a = -A.bracket a b := by
  have h := A.alt (a + b)
  rw [A.add_left, A.add_right, A.add_right, A.alt, A.alt] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa using h

end OMA.P_mo_431086

open OMA.S_mo_431086 OMA.P_mo_431086 in
/-- Solve the linear coefficient equations explicitly, check F2/F3 cases exhaustively, expand
the commutator via biadditivity and the associativity defect, and build the BCH 3-jet with
B = [x,y]/2 and cubic polarizations -([y,[x,z]]+[z,[x,y]])/12, ([x,[y,z]]+[y,[x,z]])/12. -/
theorem OMA.solution : type_of% @OMA.S_mo_431086.main := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · intro R _ ⟨i2, h2⟩ ⟨i3, h3⟩ F
    refine ⟨-(F.a * i2), -(F.b + 2 * F.a * -(F.a * i2)) * i3, ⟨⟨1, one_mul 1⟩, ?_, ?_⟩, ?_⟩
    · linear_combination (-F.a) * h2
    · linear_combination (-(F.b + 2 * F.a * -(F.a * i2))) * h3
    · rintro l2 l3 ⟨-, e1, e2⟩
      have hl2 : l2 = -(F.a * i2) := by linear_combination i2 * e1 - l2 * h2
      refine ⟨hl2, ?_⟩
      rw [hl2] at e2
      linear_combination i3 * e2 - l3 * h3
  · decide +kernel
  · rintro ⟨u, l2, l3, ⟨v, hv⟩, h1, h2⟩
    revert hv h1
    cases u <;> cases v <;> cases l2 <;> decide +kernel
  · decide +kernel
  · rintro ⟨u, l2, l3, ⟨v, hv⟩, h1, h2⟩
    revert hv h2
    cases u <;> cases v <;> cases l2 <;> cases l3 <;> decide +kernel
  · intro V _ F
    have e : ∀ a b c, F.B (F.B a b) c = F.B a (F.B b c) + (F.P12 a b c - F.P21 a b c) := by
      intro a b c
      rw [← F.assoc_111 a b c]
      abel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [fglBracket, F.B_add_left, F.B_add_right]
      abel
    · intro x y₁ y₂
      simp only [fglBracket, F.B_add_left, F.B_add_right]
      abel
    · intro x
      simp [fglBracket]
    · intro x y
      simp only [fglBracket]
      abel
    · intro x y z
      simp only [fglBracket, Bsubl, Bsubr, e]
      simp only [F.P12_symm x z y, F.P12_symm y z x, F.P12_symm z y x, F.P21_symm y x z,
        F.P21_symm z x y, F.P21_symm z y x]
      abel
    · intro G S hS hG x y
      simp only [fglBracket, hG, hS y x]
      abel
  · intro R L _ _ _ ⟨i2, h2⟩ ⟨i3, h3⟩ A
    let k : R := i2 * i2 * i3
    refine ⟨{
      B := fun x y => i2 • A.bracket x y
      B_add_left := fun a b c => by simp only [A.add_left, smul_add]
      B_add_right := fun a b c => by simp only [A.add_right, smul_add]
      P21 := fun x y z => k • (A.bracket x (A.bracket y z) + A.bracket y (A.bracket x z))
      P21_symm := fun a b c => by simp only [add_comm]
      P12 := fun x y z => -(k • (A.bracket y (A.bracket x z) + A.bracket z (A.bracket x y)))
      P12_symm := fun a b c => by simp only [add_comm]
      assoc_111 := ?_ }, ?_, ?_⟩
    · intro x y z
      simp only [A.smul_left, A.smul_right, smul_smul]
      have J := A.jacobi x y z
      rw [skew A (A.bracket y z) x, skew A (A.bracket x y) z, skew A z x, negr,
        skew A (A.bracket z x) y]
      have hR : A.bracket (A.bracket z x) y =
          -(A.bracket (A.bracket x y) z + A.bracket (A.bracket y z) x) := by
        rw [eq_neg_iff_add_eq_zero, ← J]
        abel
      have hk : i2 * i2 = k * 3 := by
        simp only [k]; linear_combination (-(i2 * i2)) * h3
      rw [hR, hk]
      module
    · intro x y
      show i2 • A.bracket x y - i2 • A.bracket y x = A.bracket x y
      rw [skew A x y, smul_neg, sub_neg_eq_add, ← add_smul, ← two_mul, h2, one_smul]
    · intro hab
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [hab, k]
