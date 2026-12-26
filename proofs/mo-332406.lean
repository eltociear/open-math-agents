import OMAStatements.S_mo_332406
/-- Monotonicity of convexHull applied to both inclusions of s ∩ t. -/
theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  intro E _ _ s t
  exact Set.subset_inter (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right)
