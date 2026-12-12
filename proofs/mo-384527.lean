import OMAStatements.S_mo_384527
import Mathlib

/-- Over the rationals a sum of squares vanishes iff every term does. -/
theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  ext z
  simp only [Set.mem_ofPred_eq, map_sum, map_pow]
  constructor
  · intro h
    exact Finset.sum_eq_zero (fun i _ => by rw [h i]; ring)
  · intro h i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
    exact (pow_eq_zero_iff two_ne_zero).mp h2
