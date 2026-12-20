import OMAStatements.S_mo_137193
/-- A complex-differentiable function on ℂ is smooth. -/
theorem OMA.solution : type_of% @OMA.S_mo_137193.main := by
  intro f hf n
  exact hf.contDiff
