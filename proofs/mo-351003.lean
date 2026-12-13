import OMAStatements.S_mo_351003
import Mathlib

open CategoryTheory in
/-- the Eilenberg-Moore adjunction; right adjoints preserve limits -/
theorem OMA.solution : type_of% @OMA.S_mo_351003.main := by
  intro C _ T
  exact ⟨⟨Monad.adj T⟩, (Monad.adj T).rightAdjoint_preservesLimits⟩
