import OMAStatements.S_mo_175940

/-- Over the field k = R = ℚ (lifted), the free module of rank two is torsion-free but every ideal has dimension at most one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro h
  obtain ⟨I, -, ⟨e⟩⟩ := (h (ULift ℚ) (ULift ℚ)).1 (Fin 2 → ULift ℚ)
  have h1 := e.finrank_eq
  have h2 := Submodule.finrank_le I
  rw [Module.finrank_self, Module.finrank_fin_fun] at *
  omega
