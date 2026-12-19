import OMAStatements.S_mo_464786
/-- Spheres in a metric space are closed. -/
theorem OMA.solution : type_of% @OMA.S_mo_464786.main := by
  intro E _ c r
  exact Metric.isClosed_sphere
