import OMAStatements.S_mo_406895
/-- Isometric equivalences preserve distance, compose, and invert. -/
theorem OMA.solution : type_of% @OMA.S_mo_406895.main := by
  intro X _ e f x y
  refine ⟨e.dist_eq x y, (e.trans f).dist_eq x y, e.symm_apply_apply x⟩
