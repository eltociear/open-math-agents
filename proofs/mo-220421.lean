import OMAStatements.S_mo_220421
/-- Vandermonde determinant formula, nonvanishing for distinct nodes, and conjugation invariance gives f(gh)=f(hg). -/
theorem OMA.solution : type_of% @OMA.S_mo_220421.main := by
  refine ⟨fun n z => Matrix.det_vandermonde z, fun n z hz => ?_, fun G _ f hf g h => ?_⟩
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hz
  · have := hf g (h * g)
    rw [← this]
    congr 1
    group
