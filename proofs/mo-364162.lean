import OMAStatements.S_mo_364162
/-- infDist is nonnegative and vanishes on members of the set. -/
theorem OMA.solution : type_of% @OMA.S_mo_364162.main := fun _ _ _ _ => ⟨Metric.infDist_nonneg, fun h => Metric.infDist_zero_of_mem h⟩
