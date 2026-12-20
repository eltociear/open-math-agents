import OMAStatements.S_mo_267920
/-- The Kuratowski embedding is an isometry by `kuratowskiEmbedding.isometry`. -/
theorem OMA.solution : type_of% @OMA.S_mo_267920.main := by
  intro α _ _
  exact kuratowskiEmbedding.isometry α
