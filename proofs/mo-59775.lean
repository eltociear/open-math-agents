import OMAStatements.S_mo_59775
import Mathlib

/-- Use the characteristic sequence of `S` as constant circuits; for the diagonal part take `n = e`. -/
theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro S
    refine ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S), fun n x => rfl, fun n x => ?_⟩
    simp
  · intro f e
    refine ⟨e, ?_⟩
    cases f e e <;> simp
