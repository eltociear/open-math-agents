import OMAStatements.S_mo_291031
import Mathlib

/-- Every module over a semisimple ring is semisimple, and conversely apply the hypothesis to the ring as a module over itself. -/
theorem OMA.solution : type_of% @OMA.S_mo_291031.main := by
  intro A _
  exact ⟨fun h M _ _ => inferInstance, fun h => h A⟩
