import OMAStatements.S_mo_401373
import Mathlib

open WithConv in
/-- In the convolution monoid of linear maps H → H, S₁ is a left inverse and S₂ a right inverse of the identity, so they coincide. -/
theorem OMA.solution : type_of% @OMA.S_mo_401373.main := by
  intro R _ H _ _ S₁ S₂ h1 h2
  have e1 : (toConv S₁ : WithConv (H →ₗ[R] H)) * toConv LinearMap.id = 1 := congrArg toConv h1
  have e2 : (toConv LinearMap.id : WithConv (H →ₗ[R] H)) * toConv S₂ = 1 := congrArg toConv h2
  have h := left_inv_eq_right_inv e1 e2
  exact congrArg ofConv h
