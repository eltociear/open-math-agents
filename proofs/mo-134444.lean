import OMAStatements.S_mo_134444
/-- Triangle inequality and nonnegativity of the Lp norm (normed group structure). -/
theorem OMA.solution : type_of% @OMA.S_mo_134444.main := by
  intro α _ mu p _ f g
  exact ⟨norm_add_le f g, norm_nonneg f⟩
