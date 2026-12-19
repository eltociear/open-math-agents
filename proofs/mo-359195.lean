import OMAStatements.S_mo_359195
/-- Free group isomorphisms induce generator bijections via abelianization; bijections give congruences. -/
theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  intro X Y
  have h : Nonempty (FreeGroup X ≃* FreeGroup Y) ↔ Nonempty (X ≃ Y) :=
    ⟨fun ⟨e⟩ => ⟨Equiv.ofFreeGroupEquiv e⟩, fun ⟨e⟩ => ⟨FreeGroup.freeGroupCongr e⟩⟩
  refine ⟨h, h.trans Cardinal.eq.symm⟩
