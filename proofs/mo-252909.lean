import OMAStatements.S_mo_252909
/-- Cyclicity of trace, multiplicativity of det, and diagonal trace/det formulas. -/
theorem OMA.solution : type_of% @OMA.S_mo_252909.main := by
  intro n A B
  exact ⟨Matrix.trace_mul_comm A B, Matrix.det_mul A B,
    fun d => ⟨Matrix.trace_diagonal d, Matrix.det_diagonal⟩⟩
