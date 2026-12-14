import OMAStatements.S_mo_421221

/-- Translate with `Cardinal.lt_ord` and `Cardinal.ord_le`; for the converse take `κ = γ.card`. -/
theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  constructor
  · rintro h ⟨κ, h1, h2⟩
    rw [Cardinal.lt_ord] at h1
    rw [Cardinal.ord_le] at h2
    exact absurd (h1.trans_le h2) (not_lt.mpr h)
  · intro h
    by_contra hc
    rw [not_le] at hc
    exact h ⟨γ.card, Cardinal.lt_ord.mpr hc, Cardinal.ord_card_le γ⟩
