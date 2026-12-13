import OMAStatements.S_mo_114075
import Mathlib

/-- Extend f continuously to the line and take the primitive from a; the fundamental theorem of calculus gives the derivative. -/
theorem OMA.solution : type_of% @OMA.S_mo_114075.main := by
  intro a b hab f hf
  have hab' : a ≤ b := hab.le
  have hgc : Continuous (Set.IccExtend hab' (Set.restrict (Set.Icc a b) f)) :=
    (continuousOn_iff_continuous_restrict.1 hf).Icc_extend'
  have hgf : ∀ x ∈ Set.Icc a b, Set.IccExtend hab' (Set.restrict (Set.Icc a b) f) x = f x :=
    fun x hx => Set.IccExtend_of_mem hab' _ hx
  have hder : ∀ x : ℝ, HasDerivAt
      (fun u => ∫ t in a..u, Set.IccExtend hab' (Set.restrict (Set.Icc a b) f) t)
      (Set.IccExtend hab' (Set.restrict (Set.Icc a b) f) x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  refine ⟨fun x => ∫ t in a..x, Set.IccExtend hab' (Set.restrict (Set.Icc a b) f) t, by simp, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.2 fun x => (hder x).continuousAt).continuousOn
  · intro x hx
    rw [← hgf x ⟨hx.1.le, hx.2.le⟩]
    exact hder x
