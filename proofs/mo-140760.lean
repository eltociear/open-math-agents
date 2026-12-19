import OMAStatements.S_mo_140760
/-- Mathlib's Jordan decomposition recovers the signed measure and its parts are mutually singular. -/
theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  intro α _ s
  exact ⟨s.toSignedMeasure_toJordanDecomposition, s.toJordanDecomposition.mutuallySingular⟩
