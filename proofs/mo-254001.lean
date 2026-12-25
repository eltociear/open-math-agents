import OMAStatements.S_mo_254001
/-- Subgroup.range_subtype. -/
theorem OMA.solution : type_of% @OMA.S_mo_254001.main := by
  intro G _ H
  exact Subgroup.range_subtype H
