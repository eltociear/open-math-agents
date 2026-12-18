import OMAStatements.S_mo_256326
/-- The fundamental theorem of symmetric polynomials (Mathlib's esymmAlgHom_fin_bijective) holds unconditionally. -/
theorem OMA.solution : type_of% @OMA.S_mo_256326.main := by
  intro n _
  exact MvPolynomial.esymmAlgHom_fin_bijective ℂ n
