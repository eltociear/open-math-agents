import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R1.H2.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R1.H2.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2.H3 := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  exact fun h => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)
