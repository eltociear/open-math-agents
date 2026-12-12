import OMAStatements.S_mo_199109
/-- Mathlib's Vandermonde determinant formula, its nonvanishing criterion, and det_permute for the permutation symmetry. -/
theorem OMA.solution : type_of% @OMA.S_mo_199109.main := by
  intro N x
  refine ⟨Matrix.det_vandermonde x, sq_nonneg _, ?_, ?_⟩
  · rw [← Matrix.det_vandermonde_ne_zero_iff]
    constructor
    · intro h h0
      rw [h0] at h
      simp at h
    · intro h
      positivity
  · intro σ
    have e : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [e, Matrix.det_permute, mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
