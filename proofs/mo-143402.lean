import OMAStatements.S_mo_143402
/-- The bound is `le_opNorm`; minimality is `opNorm_le_bound`. -/
theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  intro V _ _ f
  refine ⟨fun v => ?_, fun C hC h => ?_⟩
  · rw [← Real.norm_eq_abs]; exact f.le_opNorm v
  · exact ContinuousLinearMap.opNorm_le_bound f hC (fun v => by rw [Real.norm_eq_abs]; exact h v)
