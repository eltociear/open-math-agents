import OMAStatements.S_mo_442646
/-- Direct from Mathlib: norm_star, star_smul, star_star and the C*-identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  intro A _
  exact ⟨fun a => norm_star a, fun r a => star_smul r a, fun a => star_star a,
    fun a => CStarRing.norm_star_mul_self⟩
