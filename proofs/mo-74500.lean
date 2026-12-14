import OMAStatements.S_mo_74500

/-- Restriction of scalars does not change the underlying function, so membership in range and kernel, injectivity and surjectivity are unchanged. -/
theorem OMA.solution : type_of% @OMA.S_mo_74500.main := by
  intro A B M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β
  refine ⟨fun h => ?_, fun h => h, fun h => h⟩
  ext x
  have := SetLike.ext_iff.mp h x
  simpa using this
