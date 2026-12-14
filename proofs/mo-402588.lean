import OMAStatements.S_mo_402588

/-- `G × G` is compact, and a locally constant function on a compact space has finite range. -/
theorem OMA.solution : type_of% @OMA.S_mo_402588.main := by
  intro G A _ _ a ha
  exact ha.range_finite
