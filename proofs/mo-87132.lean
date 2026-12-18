import OMAStatements.S_mo_87132
/-- Z/B is finite-dimensional while k[X] ⊗_{k[X]} k[X] ≅ k[X] is not finite over k. -/
theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  intro k _ V _ _ _ Z B
  rintro ⟨e⟩
  have e2 := e.trans ((TensorProduct.lid (Polynomial k) (Polynomial k)).restrictScalars k)
  have : Module.Finite k (Polynomial k) := Module.Finite.equiv e2
  exact Polynomial.not_finite this
