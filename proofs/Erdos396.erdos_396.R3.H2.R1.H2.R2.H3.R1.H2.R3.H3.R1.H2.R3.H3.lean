import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

-- Credit: @eltociear
-- If p does not divide m, the p-adic valuation of m is 0 (padicValNat.eq_zero_of_not_dvd).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H3 := fun _ _ _ h => padicValNat.eq_zero_of_not_dvd h
