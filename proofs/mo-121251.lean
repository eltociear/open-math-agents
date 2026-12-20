import OMAStatements.S_mo_121251
/-- Countable subadditivity: a countable union of null sets is null. -/
theorem OMA.solution : type_of% @OMA.S_mo_121251.main := by
  intro α _ μ s hs
  exact MeasureTheory.measure_iUnion_null hs
