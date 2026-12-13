import OMAStatements.S_mo_268889
import Mathlib

/-- Countable sets are null; an open interval has continuum cardinality, so a set of smaller cardinality contains none and has empty interior. -/
theorem OMA.solution : type_of% @OMA.S_mo_268889.main := by
  refine ⟨fun S hS => hS.measure_zero _, ?_⟩
  intro Y hY
  have key : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Y := by
    intro a b hab hsub
    have h1 := Cardinal.mk_le_mk_of_subset hsub
    rw [Cardinal.mk_Ioo_real hab] at h1
    exact absurd hY (not_lt.mpr h1)
  refine ⟨key, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  rw [Real.ball_eq_Ioo] at hball
  exact key (x - ε) (x + ε) (by linarith) hball
