import OMAStatements.S_mo_212951

open CategoryTheory

/-- A preadditive structure would give a zero morphism `1 ⟶ 0` in `Fin 2`, i.e. `1 ≤ 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  refine ⟨fun P => ?_⟩
  have f : (1 : Fin 2) ⟶ (0 : Fin 2) := 0
  exact absurd (leOfHom f) (by decide)
