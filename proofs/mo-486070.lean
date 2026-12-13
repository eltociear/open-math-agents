import OMAStatements.S_mo_486070
import Mathlib

/-- The index kills the quotient, and every rational is `index` times another rational. -/
theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H hH
  rw [eq_top_iff]
  intro q _
  have h := AddSubgroup.nsmul_index_mem H (q / H.index)
  rwa [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hH)] at h
