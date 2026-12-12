import OMAStatements.S_mo_315407
import Mathlib

/-- Restriction along `ι` is a bijection with inverse `SymmetricAlgebra.lift`; both naturality squares hold on generators. -/
theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k _
  refine ⟨fun {M A} _ _ _ _ =>
    { toFun := fun f => f.toLinearMap ∘ₗ SymmetricAlgebra.ι k M
      invFun := fun g => SymmetricAlgebra.lift g
      left_inv := fun f => by
        apply SymmetricAlgebra.algHom_ext
        rw [SymmetricAlgebra.lift_comp_ι]
        rfl
      right_inv := fun g => SymmetricAlgebra.lift_comp_ι g }, ?_, ?_⟩
  · intro M A B _ _ _ _ _ _ f ψ
    rfl
  · intro M M' A _ _ _ _ _ _ f g
    ext m
    show f (SymmetricAlgebra.lift (SymmetricAlgebra.ι k M ∘ₗ g) (SymmetricAlgebra.ι k M' m)) =
      f (SymmetricAlgebra.ι k M (g m))
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
