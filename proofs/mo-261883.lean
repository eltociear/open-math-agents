import OMAStatements.S_mo_261883
/-- A subsequence along a strictly monotone index map tends to the same limit since φ tends to infinity. -/
theorem OMA.solution : type_of% @OMA.S_mo_261883.main := by
  intro X _ u a φ hφ hu
  exact hu.comp hφ.tendsto_atTop
