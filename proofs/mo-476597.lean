import OMAStatements.S_mo_476597
import Mathlib

/-- Take `h r n = r n n + 1`: continuous coordinatewise, and it differs from `r i` at `i`. -/
theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  refine ⟨fun r n => r n n + 1, ?_, ?_⟩
  · refine continuous_pi fun n => ?_
    exact (continuous_of_discreteTopology (f := fun m : ℕ => m + 1)).comp
      ((continuous_apply n).comp (continuous_apply n))
  · intro r i h
    have := congrFun h i
    simp at this
