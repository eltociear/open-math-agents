import OMAStatements.S_mo_473747
/-- Each directional derivative of a linear map is the diagonal matrix entry f(e_i)_i. -/
theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro n f x
  have hd : ∀ i : Fin n,
      deriv (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) i) 0
        = f (Pi.single i 1) i := by
    intro i
    have : (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) i)
        = fun t => f x i + t * f (Pi.single i 1) i := by
      funext t; simp [map_add, map_smul]
    rw [this]
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (f (Pi.single i 1) i)).const_add (f x i)
    simp [h.deriv]
  simp_rw [hd]
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)) f, Matrix.trace]
  simp [LinearMap.toMatrix_apply]
