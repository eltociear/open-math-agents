import OMAStatements.S_mo_479330
import Mathlib

/-- An adjunction is determined by its unit. -/
theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C _ D _ F G adj₁ adj₂ h
  have h2 : adj₁ = adj₂ := CategoryTheory.Adjunction.ext h
  exact ⟨by rw [h2], h2⟩
