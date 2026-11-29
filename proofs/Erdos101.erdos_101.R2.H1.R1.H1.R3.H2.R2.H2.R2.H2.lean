import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H2 := by
  intro I f k h
  have := Finset.card_nsmul_le_sum I f k h
  simpa [mul_comm] using this
