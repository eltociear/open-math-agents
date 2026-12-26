import OMAStatements.S_mo_143046
/-- The convex hull is convex (convex_convexHull). -/
theorem OMA.solution : type_of% @OMA.S_mo_143046.main := by
  intro s
  exact convex_convexHull ℝ s
