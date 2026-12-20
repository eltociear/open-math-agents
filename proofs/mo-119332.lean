import OMAStatements.S_mo_119332
/-- Isometries compose and are injective. -/
theorem OMA.solution : type_of% @OMA.S_mo_119332.main := by
  intro X Y Z _ _ _ f g hf hg
  exact ⟨hg.comp hf, hf.injective⟩
