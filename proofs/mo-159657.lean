import OMAStatements.S_mo_159657
/-- DVRs are PIDs, and PIDs are Noetherian. -/
theorem OMA.solution : type_of% @OMA.S_mo_159657.main := by
  intro R _ _ _
  exact ⟨inferInstance, inferInstance⟩
