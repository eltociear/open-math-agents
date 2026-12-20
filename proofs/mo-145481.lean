import OMAStatements.S_mo_145481
/-- Maximum modulus principle on a bounded set: `Complex.exists_mem_frontier_isMaxOn_norm`. -/
theorem OMA.solution : type_of% @OMA.S_mo_145481.main := by
  intro f U hb hne hd
  exact Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
