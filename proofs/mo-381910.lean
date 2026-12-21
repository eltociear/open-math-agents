import OMAStatements.S_mo_381910
/-- The norm on bounded continuous functions satisfies norm_add_le. -/
theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  intro α E _ _ f g
  exact norm_add_le f g
