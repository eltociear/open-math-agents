import OMAStatements.S_mo_260421
import Mathlib

/-- take imaginary parts of the Hermitian symmetry and linearity identities -/
theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H hs ha hc E
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have h := congrArg Complex.im (hc u u)
    rw [Complex.star_def, Complex.conj_im] at h
    show (H u u).im = 0
    linarith
  · intro u v
    show (H v u).im = -(H u v).im
    rw [hc u v, Complex.star_def, Complex.conj_im]
  · intro r u v
    show (H ((r : ℂ) • u) v).im = r * (H u v).im
    rw [hs, Complex.im_ofReal_mul]
  · intro u₁ u₂ v
    show (H (u₁ + u₂) v).im = (H u₁ v).im + (H u₂ v).im
    rw [ha, Complex.add_im]
  · intro r u v
    show (H u ((r : ℂ) • v)).im = r * (H u v).im
    rw [hc ((r : ℂ) • v) u, hs, hc u v]
    simp
  · intro u v₁ v₂
    show (H u (v₁ + v₂)).im = (H u v₁).im + (H u v₂).im
    rw [hc (v₁ + v₂) u, ha, hc u v₁, hc u v₂]
    simp
  · intro u v
    show H u v = (((H (Complex.I • u) v).im : ℝ) : ℂ) + Complex.I * (((H u v).im : ℝ) : ℂ)
    rw [hs]
    apply Complex.ext <;> simp
