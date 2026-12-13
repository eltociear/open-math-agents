import OMAStatements.S_mo_324533
import Mathlib

open MeasureTheory in
/-- Measure preservation gives μ(Φ '' G₀) = μ(G₀) < ∞, so the difference Φ '' G₀ \ G₀ is null and cannot contain a nonempty open set of positive measure. -/
theorem OMA.solution : type_of% @OMA.S_mo_324533.main := by
  intro M _ _ μ _ Φ hΦ G hG hfin hsub U hUo hUne hU
  have h1 : μ (Φ '' G) = μ G := by
    rw [Φ.image_eq_preimage_symm]
    exact (MeasurePreserving.symm Φ hΦ).measure_preimage hG.nullMeasurableSet
  have h2 : μ (Φ '' G \ G) = 0 := by
    rw [measure_sdiff hsub hG.nullMeasurableSet hfin.ne, h1, tsub_self]
  exact (hUo.measure_pos μ hUne).ne' (measure_mono_null hU h2)
