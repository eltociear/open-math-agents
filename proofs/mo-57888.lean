import OMAStatements.S_mo_57888
import Mathlib

/-- The Gram sum is the dot product of star (U v_i) with U v_j, which collapses using Uᴴ U = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_57888.main := by
  intro n k U v i j
  have hU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have h1 : ∑ m : Fin n, star (U.1.mulVec (v i) m) * U.1.mulVec (v j) m =
      dotProduct (star (U.1.mulVec (v i))) (U.1.mulVec (v j)) := rfl
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec]
  rfl
