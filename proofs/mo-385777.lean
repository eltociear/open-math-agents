import OMAStatements.S_mo_385777
/-- The operator norm bound `ContinuousLinearMap.le_opNorm`. -/
theorem OMA.solution : type_of% @OMA.S_mo_385777.main := by
  intro E _ _ f x
  exact f.le_opNorm x
