import OMAStatements.S_mo_239311
import Mathlib

/-- Injectivity from the second coordinate (b ≠ 0), norms by multiplicativity, and the symplectic identity by expanding real and imaginary parts. -/
theorem OMA.solution : type_of% @OMA.S_mo_239311.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  refine ⟨?_, ?_, ?_, by nlinarith⟩
  · intro z w h
    have h2 := congrArg Prod.snd h
    simp only [OMA.S_mo_239311.discMap] at h2
    exact mul_left_cancel₀ (by exact_mod_cast hb.ne') h2
  · intro z hz
    simp [OMA.S_mo_239311.discMap, hz, abs_of_pos ha, abs_of_pos hb]
  · intro u v
    simp only [OMA.S_mo_239311.omegaStd, OMA.S_mo_239311.omegaC, OMA.S_mo_239311.discMap]
    simp [Complex.mul_im, Complex.mul_re]
    ring
