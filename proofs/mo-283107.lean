import OMAStatements.S_mo_283107
import Mathlib

namespace OMA.P_mo_283107
open TensorProduct OMA.S_mo_283107

theorem comul_tmul (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (b₁ b₂ : B) :
    comul A B (b₁ ⊗ₜ[A] b₂) = b₁ ⊗ₜ[A] ((1 : B) ⊗ₜ[A] b₂) := rfl

theorem counit_tmul (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (b₁ b₂ : B) :
    counit A B (b₁ ⊗ₜ[A] b₂) = b₁ * b₂ := rfl

end OMA.P_mo_283107

/-- All identities are linear, so it suffices to check them on pure tensors, where both sides evaluate to the same pure tensor. -/
theorem OMA.solution : type_of% @OMA.S_mo_283107.main := by
  intro A B _ _ _
  refine ⟨fun b => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
  · apply TensorProduct.ext'
    intro x y
    simp [OMA.P_mo_283107.comul_tmul, OMA.P_mo_283107.counit_tmul, mul_assoc]
