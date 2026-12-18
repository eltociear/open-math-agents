import OMAStatements.S_mo_308250
/-- With X = Y = ℝ and f x y = x, at (1,1) the line through (1,0) and (1,1) is vertical and never meets the y-axis. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308250.main) := by
  intro h
  have hu : (Set.univ : Set ℝ) ∈ OMA.S_mo_308250.NumberSystems := by
    simp [OMA.S_mo_308250.NumberSystems]
  obtain ⟨rev, hrev⟩ := h Set.univ Set.univ hu hu (fun x _ => ⟨x.val, trivial⟩)
  obtain ⟨⟨_, t, ht, _⟩, _⟩ := hrev ⟨1, trivial⟩ ⟨1, trivial⟩
  norm_num at ht
