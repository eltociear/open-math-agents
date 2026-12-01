import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3

-- Credit: @eltociear
-- If p does not divide m, p does not occur in the factorization of m (Nat.factorization_eq_zero_of_not_dvd).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3.H3 := fun _ _ _ h => Nat.factorization_eq_zero_of_not_dvd h
