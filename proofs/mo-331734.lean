import OMAStatements.S_mo_331734
/-- derivative (f^p) = p * f^(p-1) * f' and (p : k) = 0 in characteristic p. -/
theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro k _ p _ _ f
  rw [Polynomial.derivative_pow]
  have : (p : Polynomial k) = 0 := by
    rw [← map_natCast Polynomial.C, CharP.cast_eq_zero, map_zero]
  simp [this]
