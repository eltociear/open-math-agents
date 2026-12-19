import OMAStatements.S_mo_396645
/-- |z - t| ≥ |Im(z - t)| = Im z > 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_396645.main := by
  intro z hz t
  have h1 : z.im ≤ ‖z - (t : ℂ)‖ := by
    have := Complex.abs_im_le_norm (z - (t : ℂ))
    simp at this
    exact le_trans (le_abs_self _) this
  refine ⟨h1, ?_⟩
  intro h
  rw [h, norm_zero] at h1
  linarith
