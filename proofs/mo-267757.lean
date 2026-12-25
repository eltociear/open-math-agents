import OMAStatements.S_mo_267757
/-- norm_add_le and norm_smul with Real.norm_eq_abs. -/
theorem OMA.solution : type_of% @OMA.S_mo_267757.main := by
  intro E _ _
  exact ⟨fun x y => norm_add_le x y, fun c x => by rw [norm_smul, Real.norm_eq_abs]⟩
