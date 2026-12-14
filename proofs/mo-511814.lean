import OMAStatements.S_mo_511814

/-- The sup norm can only decrease under composition, and the functor laws hold pointwise by definition. -/
theorem OMA.solution : type_of% @OMA.S_mo_511814.main := by
  refine ⟨fun M N _ _ f g => ?_, fun M _ => ?_, fun L M N _ _ _ f₁ f₂ => ?_⟩
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun x => ?_
    exact g.norm_coe_le_norm (f x)
  · exact StarAlgHom.ext fun g => by ext x; rfl
  · exact StarAlgHom.ext fun g => by ext x; rfl
