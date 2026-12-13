import OMAStatements.S_mo_236113
/-- Algebraically closed fields are infinite, every polynomial splits, and nonzero-degree polynomials have roots. -/
theorem OMA.solution : type_of% @OMA.S_mo_236113.main := by
  intro K _ _
  refine ⟨inferInstance, fun p => IsAlgClosed.splits p, fun p hp => ?_⟩
  exact IsAlgClosed.exists_root p hp
