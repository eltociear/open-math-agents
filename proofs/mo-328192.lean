import OMAStatements.S_mo_328192
import Mathlib

/-- every subset of a Noetherian space is compact -/
theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  intro X _ _
  exact ⟨inferInstance, fun S => TopologicalSpace.NoetherianSpace.isCompact S,
    fun U V _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
