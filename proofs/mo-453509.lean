import OMAStatements.S_mo_453509
import Mathlib

/-- Rank-nullity for `f` and for the quotient by the range, then integer arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_453509.main := by
  intro k V W _ _ _ _ _ _ _ f
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  omega
