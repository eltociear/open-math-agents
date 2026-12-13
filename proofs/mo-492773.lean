import OMAStatements.S_mo_492773
import Mathlib

/-- Unfold the 2x2 minors; antisymmetry, the determinant scaling and the Plücker relation are polynomial identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_492773.main := by
  intro R _ n A
  refine ⟨fun i j => by simp only [OMA.S_mo_492773.minor2]; ring, fun g i j => ?_,
    fun i j k l => by simp only [OMA.S_mo_492773.minor2]; ring⟩
  simp only [OMA.S_mo_492773.minor2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring
