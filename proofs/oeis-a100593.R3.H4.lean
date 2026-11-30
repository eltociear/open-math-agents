import OMAReductions.R_oeis_a100593_R3

-- Credit: @eltociear
-- 33 is not a sum of two semiprimes: the finite check over s < 17 is already carried out by the
-- reduction's own lemma h4_true (semiprimality made decidable through sp_dec).

theorem OMA.solution : OMA.R_oeis_a100593_R3.H4 := OMA.R_oeis_a100593_R3.h4_true
