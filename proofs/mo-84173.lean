import OMAStatements.S_mo_84173
import Mathlib

namespace OMA.P_mo_84173

open OMA.S_mo_84173

variable {A : Type} [CommRing A]

theorem d_zero (D : RingDeriv A) : D.toFun 0 = 0 := by
  have h := D.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem d_neg (D : RingDeriv A) (x : A) : D.toFun (-x) = -D.toFun x := by
  have h := D.map_add x (-x)
  rw [add_neg_cancel, d_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem d_sub (D : RingDeriv A) (x y : A) : D.toFun (x - y) = D.toFun x - D.toFun y := by
  rw [sub_eq_add_neg, D.map_add, d_neg, sub_eq_add_neg]

theorem d_add (D : RingDeriv A) (x y : A) : D.toFun (x + y) = D.toFun x + D.toFun y :=
  D.map_add x y

theorem d_mul (D : RingDeriv A) (x y : A) : D.toFun (x * y) = D.toFun x * y + x * D.toFun y :=
  D.map_mul x y

theorem jac (X₁ X₂ P₁ P₂ : RingDeriv A)
    (h1 : ∀ f : A, P₁.toFun (X₁.toFun f) = X₁.toFun (P₁.toFun f))
    (h2 : ∀ f : A, P₁.toFun (X₂.toFun f) = X₂.toFun (P₁.toFun f))
    (h3 : ∀ f : A, P₂.toFun (X₁.toFun f) = X₁.toFun (P₂.toFun f))
    (h4 : ∀ f : A, P₂.toFun (X₂.toFun f) = X₂.toFun (P₂.toFun f))
    (h5 : ∀ f : A, P₁.toFun (P₂.toFun f) = P₂.toFun (P₁.toFun f)) (f g h : A) :
    nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g =
          (X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f)) *
            (P₁.toFun g * P₂.toFun h - P₂.toFun g * P₁.toFun h) +
          (X₂.toFun (X₁.toFun g) - X₁.toFun (X₂.toFun g)) *
            (P₁.toFun h * P₂.toFun f - P₂.toFun h * P₁.toFun f) +
          (X₂.toFun (X₁.toFun h) - X₁.toFun (X₂.toFun h)) *
            (P₁.toFun f * P₂.toFun g - P₂.toFun f * P₁.toFun g) := by
  simp only [nhBracket, d_sub, d_add, d_mul, h1, h2, h3, h4, h5]
  ring

end OMA.P_mo_84173

open OMA.P_mo_84173 OMA.S_mo_84173 in
/-- Expand the bracket with the derivation rules; antisymmetry and Leibniz are ring identities, the Jacobiator is computed by a ring identity after commuting the mixed second derivatives, and testing it on the coordinates p₁, p₂ isolates the commutator of X₁ and X₂. -/
theorem OMA.solution : type_of% @OMA.S_mo_84173.main := by
  intro A _ X₁ X₂ P₁ P₂ h1 h2 h3 h4 h5
  refine ⟨?_, ?_, jac X₁ X₂ P₁ P₂ h1 h2 h3 h4 h5, ?_⟩
  · intro f g
    simp only [nhBracket]
    ring
  · intro f g h
    simp only [nhBracket, d_mul]
    ring
  · intro p₁ p₂ a1 a2 a3 a4 b1 b2 b3 b4
    constructor
    · intro hJ f
      have h := hJ f p₁ p₂
      rw [jac X₁ X₂ P₁ P₂ h1 h2 h3 h4 h5] at h
      simp only [a1, a2, a3, a4, b1, b2, b3, b4, d_zero] at h
      have h' : X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f) = 0 := by
        linear_combination h
      exact (sub_eq_zero.1 h').symm
    · intro hc f g h
      rw [jac X₁ X₂ P₁ P₂ h1 h2 h3 h4 h5]
      simp only [hc, sub_self, zero_mul, add_zero]
