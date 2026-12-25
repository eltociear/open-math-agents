import OMAStatements.S_mo_26346
/-- From v + f = k + 2 and f > 0 get v < k + 2, then div_lt_one. -/
theorem OMA.solution : type_of% @OMA.S_mo_26346.main := by
  intro v f k h hf
  have hv : v < k + 2 := by omega
  rw [div_lt_one (by positivity)]
  exact_mod_cast hv
