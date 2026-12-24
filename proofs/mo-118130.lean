import OMAStatements.S_mo_118130
/-- A nonnegative integrable function has zero integral iff it vanishes a.e. -/
theorem OMA.solution : type_of% @OMA.S_mo_118130.main := by
  intro α _ μ f hf hfi
  exact MeasureTheory.integral_eq_zero_iff_of_nonneg hf hfi
