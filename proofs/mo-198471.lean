import OMAStatements.S_mo_198471
/-- Transitivity of `≤`. -/
theorem OMA.solution : type_of% @OMA.S_mo_198471.main := by
  intro x e1 e2 h t ht
  exact le_trans h ht
