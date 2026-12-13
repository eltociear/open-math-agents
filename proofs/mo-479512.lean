import OMAStatements.S_mo_479512
import Mathlib

/-- All terms away from j cancel, and at j the two absolute values open with known signs since |bdy j| ≤ 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  intro ι _ _ bdy j h1 h2
  have key : OMA.S_mo_479512.massNorm (bdy + Pi.single j 1) -
      OMA.S_mo_479512.massNorm (bdy - Pi.single j 1) = 2 * bdy j := by
    unfold OMA.S_mo_479512.massNorm
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  intro τ
  refine ⟨key, ?_⟩
  show Real.sign (OMA.S_mo_479512.massNorm (bdy + Pi.single j 1) -
      OMA.S_mo_479512.massNorm (bdy - Pi.single j 1)) = _
  rw [key]
  rcases lt_trichotomy (bdy j) 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith)]
  · rw [h]; simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (by linarith)]
