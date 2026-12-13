import OMAStatements.S_mo_501691
import Mathlib

/-- The Neumann series lemmas for complete normed rings. -/
theorem OMA.solution : type_of% @OMA.S_mo_501691.main := by
  intro A _ _ _ x hx
  exact ⟨summable_geometric_of_norm_lt_one hx, (Units.oneSub x hx).isUnit,
    mul_neg_geom_series x hx, geom_series_mul_neg x hx⟩
