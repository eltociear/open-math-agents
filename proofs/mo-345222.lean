import OMAStatements.S_mo_345222
/-- Exactness at A ⊕ D' adjusts a lift d0 of a by the unit r with subE (q d0) e = unitE r; exactness at B lifts b - p a through c'. -/
theorem OMA.solution : type_of% @OMA.S_mo_345222.main := by
  intro A B C D E R zB zC add neg j j' p c c' q unitD unitE subD subE
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨?_, ?_⟩
  · intro a e
    constructor
    · intro h
      have hpe : p a = c' e := h9 _ _ h
      have hja : j a = zC := by rw [← h1, hpe, h4]
      obtain ⟨d0, hd0⟩ := h2 a hja
      have hz : c' (subE (q d0) e) = zB := by
        rw [h15, h10, hd0, hpe, h8]
      obtain ⟨r, hr⟩ := h11 _ hz
      refine ⟨subD d0 (unitD r), ?_, ?_⟩
      · rw [h13, hd0]
      · rw [h14, h12, ← hr, h16]
    · rintro ⟨d, rfl, rfl⟩
      rw [h10, h8]
  · intro b
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨e, he⟩ := h3 _ (h6 a b ha)
      exact ⟨a, e, by rw [he, h7]⟩
    · rintro ⟨a, e, rfl⟩
      exact ⟨a, h5 a e⟩
