import OMAStatements.S_mo_341814
/-- Take the real bundle with the same weights and powers and trivial transition; the isomorphism uses i = j = 0, r = L.transition, s = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_341814.main := by
  have key : ∀ L : OMA.S_mo_341814.LineBundleData ℂ, OMA.S_mo_341814.HasRealStructure L := by
    intro L
    refine ⟨⟨L.aWeight, L.bWeight, 1, L.aPower, L.bPower, L.equivariant⟩, L.transition, 1, 0, 0,
      ?_, ?_, ?_, ?_, ?_⟩ <;> simp [OMA.S_mo_341814.complexify]
  exact ⟨key, key _⟩
