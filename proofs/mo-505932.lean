import OMAStatements.S_mo_505932
/-- AE strong measurability is closed under addition (`AEStronglyMeasurable.add`). -/
theorem OMA.solution : type_of% @OMA.S_mo_505932.main := by
  intro α X _ _ mu f g hf hg
  exact hf.add hg
