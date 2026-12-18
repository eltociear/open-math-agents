import OMAStatements.S_mo_180096
/-- Equations follow from naturality along eval and arrows from the unit; conversely sections give naturality and curry gives monoidality. -/
theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i s hs => ?_, fun i j h v => ?_⟩
    · rw [h2 _ _ s hs, h1]
    · obtain ⟨e, he, hev⟩ := D.eval i j
      rw [← hev, ← hev, h2 _ _ e he, h3]
  · rintro ⟨h1, h2⟩
    have hu : g _ (D.eps 1) = D.eps 1 := by
      obtain ⟨s, hs, hse⟩ := D.identitySection
      have := h1 _ s hs
      rw [hse] at this
      exact this
    have hnat : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f → ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, hs, hsf⟩ := D.sectionOf i j f hf
      subst hsf
      rw [← h2, h1 _ s hs]
    refine ⟨hu, hnat, fun i j v w => ?_⟩
    obtain ⟨c, hc, hcv⟩ := D.curry i j
    rw [← hcv, ← hcv, ← h2, hnat _ _ c hc]
