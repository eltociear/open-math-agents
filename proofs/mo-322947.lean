import OMAStatements.S_mo_322947
/-- symm_apply_apply plus dist_triangle. -/
theorem OMA.solution : type_of% @OMA.S_mo_322947.main := by
  intro X _ e x
  exact ⟨e.symm_apply_apply x, dist_triangle _ _ _⟩
