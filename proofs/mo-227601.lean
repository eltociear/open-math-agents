import OMAStatements.S_mo_227601
import Mathlib

/-- Cantor's theorem, monotonicity of cardinal powers, and the two König cofinality lemmas from Mathlib. -/
theorem OMA.solution : type_of% @OMA.S_mo_227601.main := by
  refine ⟨fun κ => Cardinal.cantor κ, fun κ μ h => ?_, fun κ h => ⟨?_, ?_⟩⟩
  · exact Cardinal.power_le_power_left two_ne_zero h
  · exact Cardinal.lt_power_cof_ord h
  · exact Cardinal.lt_cof_ord_power h Cardinal.one_lt_two
