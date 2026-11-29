import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R2.H2.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R2_H2_R2.H1 := by
  intro A B h
  exact Finset.card_union_of_disjoint h
