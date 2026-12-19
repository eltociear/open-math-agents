import OMAStatements.S_mo_158669
/-- isHermitian_conjTranspose_mul_self and isHermitian_mul_conjTranspose_self. -/
theorem OMA.solution : type_of% @OMA.S_mo_158669.main := by
  intro n A
  exact ⟨Matrix.isHermitian_conjTranspose_mul_self A, Matrix.isHermitian_mul_conjTranspose_self A⟩
