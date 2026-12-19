import OMAStatements.S_mo_157952
open MeasureTheory MeasureTheory.Measure in
/-- Mathlib's `isMulLeftInvariant_haarMeasure`, `haarMeasure_self` and `haarMeasure_unique`. -/
theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, haarMeasure_self, fun mu _ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [haarMeasure_unique mu K₀, h, one_smul]
  · rw [← h]; exact haarMeasure_self
