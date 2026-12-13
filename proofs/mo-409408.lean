import OMAStatements.S_mo_409408
import Mathlib

/-- this is Mathlib's `IsGalois.card_aut_eq_finrank` -/
theorem OMA.solution : type_of% @OMA.S_mo_409408.main := by
  intro K L _ _ _ _ _
  exact IsGalois.card_aut_eq_finrank K L
