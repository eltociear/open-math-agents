import OMAStatements.S_mo_476153
/-- Zero, sums and compositions with continuous linear maps of compact operators are compact (Mathlib lemmas). -/
theorem OMA.solution : type_of% @OMA.S_mo_476153.main := by
  intro E _ _
  refine ⟨isCompactOperator_zero, fun f g hf hg => hf.add hg, fun f u hf => ⟨?_, ?_⟩⟩
  · exact hf.comp_clm u
  · exact hf.clm_comp u
