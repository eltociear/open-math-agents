import OMAStatements.S_mo_194869
/-- This is Mathlib's taylor_mean_remainder_lagrange. -/
theorem OMA.solution : type_of% @OMA.S_mo_194869.main := by
  intro f x x₀ n hx hf hf'
  exact taylor_mean_remainder_lagrange hx hf hf'
