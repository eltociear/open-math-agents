import OMAReductions.R_oeis_a285681_R1

-- Credit: @eltociear
-- With s = √5: 1/t = 10/(15+s) = (15-s)/22, 1/u = 1/(4+s) = (4-s)/11, 1/v = 2/(1+3s) = (3s-1)/22, which sum to 22/22 = 1 (field_simp and s² = 5).

namespace EltQ_oeis_a285681_R1

open OMA.S_oeis_a285681

theorem keyS : 1 / t + 1 / u + 1 / v = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  unfold t u v
  have h1 : (15 + Real.sqrt 5) / 10 ≠ 0 := by positivity
  have h2 : 4 + Real.sqrt 5 ≠ 0 := by positivity
  have h3 : (1 + 3 * Real.sqrt 5) / 2 ≠ 0 := by positivity
  field_simp
  nlinarith [hs]

end EltQ_oeis_a285681_R1

theorem OMA.solution : OMA.R_oeis_a285681_R1.H1 := EltQ_oeis_a285681_R1.keyS
