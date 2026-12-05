import OMAReductions.R_oeis_a354532_R1_H1_R1
import Mathlib

/-!
# oeis-a354532.R1.H1.R1.H1

The only odd multiples of `3` below `15` are `3` and `9`, so the conclusion holds without
using the smoothness hypothesis.
-/

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H1 := by
  intro k hodd h3 hk _
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨j, hj⟩ := h3
  omega
