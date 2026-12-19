import OMAStatements.S_mo_217558
/-- Forward: composition of compatible families is compatible; backward: take A = B, c = identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨⟨fun hu A c hc => ⟨fun i x y => ?_, fun k i j e x => ?_⟩, fun h => ?_⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · simp only [OMA.S_mo_217558.alternate]; rw [hc.1, hu.1]
  · simp only [OMA.S_mo_217558.alternate]; rw [hc.2, hu.2]
  · exact h B (fun i x => x) ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
