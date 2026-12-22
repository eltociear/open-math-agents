import OMAStatements.S_mo_283719
/-- minpoly.irreducible. -/
theorem OMA.solution : type_of% @OMA.S_mo_283719.main := by
  intro A B _ _ _ _ x hx
  exact minpoly.irreducible hx
