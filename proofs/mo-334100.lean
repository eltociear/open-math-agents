import OMAStatements.S_mo_334100
/-- Take the local inverse from the inverse function theorem in Mathlib. -/
theorem OMA.solution : type_of% @OMA.S_mo_334100.main := by
  intro E F _ _ _ _ _ _ f f' a hf
  refine ⟨hf.localInverse f f' a, hf.localInverse_apply_image, hf.eventually_left_inverse,
    hf.eventually_right_inverse, hf.to_localInverse⟩
