import OMAStatements.S_mo_345869
/-- Linearity of the derivative, `deriv_add`. -/
theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  intro f g hf hg x
  exact deriv_add (hf x) (hg x)
