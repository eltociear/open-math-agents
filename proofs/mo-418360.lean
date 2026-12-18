import OMAStatements.S_mo_418360
/-- Trace B₄ via the two recurrences; tr(B₂²) = tr(J²)/9 = sharp/9. -/
theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ h2 h4 q
  have hB2 : B₂ = -(1/3 : ℝ) • OMA.S_mo_418360.jacobi R x := by
    ext i j; have := h2 i j; simp only [Matrix.smul_apply, smul_eq_mul]; linarith
  have hB4 : B₄ = (1/5 : ℝ) • (-(B₂ * B₂) - (1/2 : ℝ) • D) := by
    ext i j; have := h4 i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; linarith
  have hs : (OMA.S_mo_418360.jacobi R x * OMA.S_mo_418360.jacobi R x).trace
      = OMA.S_mo_418360.sharp R R x := by
    simp [Matrix.trace, Matrix.mul_apply, OMA.S_mo_418360.sharp]
  have ht : B₄.trace = -(9 * D.trace + 2 * OMA.S_mo_418360.sharp R R x) / 90 := by
    rw [hB4, hB2, ← hs]
    simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_neg, smul_mul_smul_comm,
      neg_mul, mul_neg, neg_neg, smul_eq_mul]
    ring
  rw [ht]; constructor <;> intro h <;> linarith
