import OMAStatements.S_mo_486074
import Mathlib

/-- A symmetric structure is a braided structure plus a propositional symmetry axiom, so the forgetful map is injective with image the braidings satisfying that axiom. -/
theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  refine ⟨?_, fun b => ⟨?_, fun h => ?_⟩⟩
  · intro s t h
    cases s
    cases t
    dsimp only at h
    subst h
    rfl
  · rintro ⟨s, rfl⟩ X Y
    exact s.symmetry X Y
  · exact ⟨{ toBraidedCategory := b, symmetry := h }, rfl⟩
