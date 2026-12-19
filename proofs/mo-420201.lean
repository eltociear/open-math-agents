import OMAStatements.S_mo_420201
/-- LipschitzWith.comp and LipschitzWith.dist_le_mul. -/
theorem OMA.solution : type_of% @OMA.S_mo_420201.main := fun _ _ _ _ _ _ _ _ _ _ hf hg => ⟨hg.comp hf, fun x y => hf.dist_le_mul x y⟩
