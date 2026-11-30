import OMAReductions.R_oeis_a397501_R1

-- Credit: @eltociear
-- The hypotheses `Even n` and `Odd n` contradict each other, so the step holds vacuously.

theorem OMA.solution : OMA.R_oeis_a397501_R1.H1 := fun _ he ho =>
  absurd he (Nat.not_even_iff_odd.mpr ho)
