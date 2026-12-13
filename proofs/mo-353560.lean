import OMAStatements.S_mo_353560
import Mathlib

/-- The map is a product of a rotation and the identity so it preserves the product measure, but the invariant set univ × (closed ball of radius 1/4) has measure 1/2, contradicting ergodicity. -/
theorem OMA.solution : type_of% @OMA.S_mo_353560.main := by
  intro α
  have hmp : MeasureTheory.MeasurePreserving
      (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (p.1 + α, p.2))
      MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume α).prod
      (MeasureTheory.MeasurePreserving.id MeasureTheory.volume)
  refine ⟨hmp, fun herg => ?_⟩
  have hT : MeasureTheory.volume (Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4))
      = ENNReal.ofReal (1 / 2) := by
    rw [AddCircle.volume_closedBall]
    norm_num
  have hs : MeasurableSet (Set.univ ×ˢ Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4) :
      Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) :=
    MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hinv : (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (p.1 + α, p.2)) ⁻¹'
      (Set.univ ×ˢ Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4))
      = Set.univ ×ˢ Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4) := by
    ext p
    simp
  have hμ : MeasureTheory.volume (Set.univ ×ˢ Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4) :
      Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) = ENNReal.ofReal (1 / 2) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hT,
      AddCircle.measure_univ]
    simp
  have huniv : MeasureTheory.volume (Set.univ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
      = 1 := by
    rw [← Set.univ_prod_univ, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_prod, AddCircle.measure_univ]
    simp
  have hlt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  rcases herg.toPreErgodic.measure_self_or_compl_eq_zero hs hinv with h | h
  · rw [hμ] at h
    simp at h
  · rw [MeasureTheory.measure_compl hs (by rw [hμ]; exact ENNReal.ofReal_ne_top), huniv, hμ,
      tsub_eq_zero_iff_le] at h
    exact absurd h (not_le.mpr hlt)
