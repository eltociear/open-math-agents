import OMAStatements.S_mo_112558
/-- SetLike.GradedMul.mul_mem. -/
theorem OMA.solution : type_of% @OMA.S_mo_112558.main := by
  intro ι R S _ _ _ A _ i j gi gj hi hj
  exact SetLike.GradedMul.mul_mem hi hj
