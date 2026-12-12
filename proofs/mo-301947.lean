import OMAStatements.S_mo_301947
import Mathlib

/-- The statement's `S` and `T` are Mathlib's `ModularGroup.S` and `ModularGroup.T`, so this is `SL2Z_generators`. -/
theorem OMA.solution : type_of% @OMA.S_mo_301947.main := by
  have hS : OMA.S_mo_301947.S = ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hT : OMA.S_mo_301947.T = ModularGroup.T := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hS, hT]
  exact SpecialLinearGroup.SL2Z_generators
