import OMAStatements.S_mo_441174
import Mathlib

/-- This is the universal property `Abelianization.lift`, whose inverse is precomposition with `of`. -/
theorem OMA.solution : type_of% @OMA.S_mo_441174.main := by
  intro G A _ _
  constructor
  · intro φ ψ h
    exact Abelianization.hom_ext φ ψ h
  · intro f
    exact ⟨Abelianization.lift f, Abelianization.lift.symm_apply_apply f⟩
