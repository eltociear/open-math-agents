import OMAStatements.S_mo_495057

/-- If `j a = j b` then `a` and `b` have the same members, so they are equal by extensionality. -/
theorem OMA.solution : type_of% @OMA.S_mo_495057.main := by
  intro M mem j ext h a b hab
  apply ext
  intro z
  rw [h z a, h z b, hab]
