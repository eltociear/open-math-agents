import OMAStatements.S_mo_109636
/-- A strictly monotone self-map of a well-order is inflationary. -/
theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  intro f hf a
  exact hf.le_apply
