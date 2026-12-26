import OMAStatements.S_mo_325252
/-- map_one and map_mul of the monoid hom, evaluated at a. -/
theorem OMA.solution : type_of% @OMA.S_mo_325252.main := by
  intro G A _ _ _ ρ g h a
  refine ⟨?_, ?_⟩
  · rw [map_one]; rfl
  · rw [map_mul]; rfl
