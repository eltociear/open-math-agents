import OMAStatements.S_mo_391903
import Mathlib

/-- Expand the Jordan products; both identities are identities in the free noncommutative ring. -/
theorem OMA.solution : type_of% @OMA.S_mo_391903.main := by
  intro A _ x y
  constructor
  · intro z
    simp only [OMA.S_mo_391903.commLeftJMul, OMA.S_mo_391903.leftJMul, OMA.S_mo_391903.jMul]
    noncomm_ring
  · intro u v
    simp only [OMA.S_mo_391903.commLeftJMul, OMA.S_mo_391903.leftJMul, OMA.S_mo_391903.jMul]
    noncomm_ring
