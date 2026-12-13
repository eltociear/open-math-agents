import OMAStatements.S_mo_280467
import Mathlib

/-- the real spectrum of `star a * a` is nonnegative, so `-1` is not in it -/
theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  have h : (-1 : ℝ) ∉ spectrum ℝ (star a * a) := fun h => by
    have h0 := spectrum_star_mul_self_nonneg (b := a) (-1) h
    linarith
  rw [spectrum.notMem_iff] at h
  have h2 : algebraMap ℝ A (-1) - star a * a = -(1 + star a * a) := by
    rw [map_neg, map_one]; abel
  rw [h2] at h
  exact (IsUnit.neg_iff _).mp h
