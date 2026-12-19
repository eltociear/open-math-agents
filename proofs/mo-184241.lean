import OMAStatements.S_mo_184241
/-- A covering map is continuous and open, by `IsCoveringMap.continuous` and `IsCoveringMap.isOpenMap`. -/
theorem OMA.solution : type_of% @OMA.S_mo_184241.main := by
  intro E X _ _ f hf
  exact ⟨hf.continuous, hf.isOpenMap⟩
