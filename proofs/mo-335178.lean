import OMAStatements.S_mo_335178
/-- Each half-space is convex (convex_halfSpace_le) and intersections of convex sets are convex. -/
theorem OMA.solution : type_of% @OMA.S_mo_335178.main := by
  intro ι f c
  exact convex_iInter fun i => convex_halfSpace_le (f i).isLinear (c i)
