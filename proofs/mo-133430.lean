import OMAStatements.S_mo_133430
/-- Fields of IsTree. -/
theorem OMA.solution : type_of% @OMA.S_mo_133430.main := by
  intro V G h
  exact ⟨h.connected, h.isAcyclic⟩
