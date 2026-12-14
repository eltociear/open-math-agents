import OMAStatements.S_mo_380877

/-- Maschke's theorem from Mathlib, after rewriting `Fintype.card` as `Nat.card`. -/
theorem OMA.solution : type_of% @OMA.S_mo_380877.main := by
  intro F G _ _ _ h
  have : NeZero (Nat.card G : F) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  infer_instance
