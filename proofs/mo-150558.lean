import OMAStatements.S_mo_150558
/-- Mathlib's `integral_gaussian` holds for every real b (both sides vanish when b ≤ 0). -/
theorem OMA.solution : type_of% @OMA.S_mo_150558.main := by
  intro b
  exact integral_gaussian b
