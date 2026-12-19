import OMAStatements.S_mo_406231
/-- The root set is contained in the finite multiset of roots. -/
theorem OMA.solution : type_of% @OMA.S_mo_406231.main := by
  intro p hp
  exact (p.roots.toFinset.finite_toSet).subset (fun x hx => by
    simpa [Polynomial.mem_roots hp] using hx)
