import OMAStatements.S_mo_108963
/-- Mean value theorem: a differentiable map with zero derivative on a normed space is constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_108963.main := by
  intro E _ _ f hf hd x y
  exact is_const_of_fderiv_eq_zero hf hd x y
