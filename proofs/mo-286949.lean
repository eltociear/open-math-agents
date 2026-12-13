import OMAStatements.S_mo_286949
import Mathlib

/-- `Opens X` is a frame and `Opens.comap` is a frame homomorphism -/
theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  refine ⟨fun X _ U ι V => inf_iSup_eq U V, fun X Y _ _ f hf => ?_⟩
  refine ⟨TopologicalSpace.Opens.comap ⟨f, hf⟩, ?_, ?_, ?_, ?_⟩
  · exact map_bot _
  · exact map_top _
  · intro U V; exact map_inf _ U V
  · intro ι V; exact map_iSup _ V
