import OMAStatements.S_mo_414270
/-- The Prop fields are unconstrained: take Vt = Unit, N = Empty, so no homeomorphism exists. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414270.main) := by
  intro h
  let D : OMA.S_mo_414270.AdePlumbingData Unit Empty Unit Empty :=
    { curve := fun _ => ∅
      zeroSection := fun _ => ∅
      actV := fun _ x => x
      actN := fun _ x => x
      actV_one := fun _ => rfl
      actV_mul := fun _ _ _ => rfl
      actN_one := fun _ => rfl
      actN_mul := fun _ _ _ => rfl
      sigma_invariant := fun _ _ hx => hx
      zero_invariant := fun _ _ hx => hx
      isADE := True
      isMinimalResolution := True
      isPlumbing := True }
  obtain ⟨⟨f, _⟩, _⟩ := h D trivial trivial trivial
  exact (f ()).elim
