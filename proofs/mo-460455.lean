import OMAStatements.S_mo_460455
import Mathlib

/-- Conjugation by a unit preserves the spectrum; the composite of two conjugate-linear isometries with unitaries is a linear isometry. -/
theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ u a
    exact spectrum.units_conjugate
  · intro H _ _ u J
    let V : H ≃ₛₗᵢ[starRingEnd ℂ] H := J.trans u
    let W : H ≃ₗᵢ[ℂ] H := V.trans V
    exact ⟨W, fun x => rfl⟩
