import OMAStatements.S_mo_249845
/-- The tangent roots are the 64 odd E₇ roots (E VI has real dimension 64), so finrank is 64, not 32. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249845.main) := by
  intro h
  rw [Module.finrank_fintype_fun_eq_card] at h
  revert h
  decide +kernel
