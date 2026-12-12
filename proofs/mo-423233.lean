import OMAStatements.S_mo_423233
import Mathlib

/-- Over a local ring a finitely presented flat module is free, and free modules are flat. -/
theorem OMA.solution : type_of% @OMA.S_mo_423233.main := by
  intro R M _ _ _ _ _
  exact ⟨fun h => Module.free_of_flat_of_isLocalRing, fun h => inferInstance⟩
