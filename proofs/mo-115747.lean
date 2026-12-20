import OMAStatements.S_mo_115747
/-- Variances of independent square-integrable variables add (`IndepFun.variance_add`). -/
theorem OMA.solution : type_of% @OMA.S_mo_115747.main := by
  intro Ω _ μ X Y hX hY h
  exact h.variance_add hX hY
