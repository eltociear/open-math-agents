import OMAStatements.S_mo_449300
/-- Cantor's theorem aleph0 < continuum, and the reals are not countable. -/
theorem OMA.solution : type_of% @OMA.S_mo_449300.main := by
  exact ⟨Cardinal.aleph0_lt_continuum, Cardinal.not_countable_real⟩
