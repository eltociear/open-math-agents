import OMAStatements.S_mo_491711
import Mathlib

/-- identity, composition, constant maps, and `map_pure` -/
theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨fun X U => ⟨id, Ultrafilter.map_id U⟩, ?_, ?_, ?_⟩
  · rintro X Y Z U V W ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f ∘ g, ?_⟩
    rw [← hf, ← hg, Ultrafilter.map_map]
  · intro X Y x V
    refine ⟨fun _ => x, Ultrafilter.coe_injective ?_⟩
    rw [Ultrafilter.coe_map, Ultrafilter.coe_pure]
    exact Filter.map_const
  · rintro X Y U y ⟨f, hf⟩
    exact ⟨f y, by rw [← hf, Ultrafilter.map_pure]⟩
