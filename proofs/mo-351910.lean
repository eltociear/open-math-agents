import OMAStatements.S_mo_351910
import Mathlib

/-- If c g = g then ω g = (ω g)⁻¹ so ω g squares to one; ω(g c(g)) = ω g (ω g)⁻¹ = 1; the example is G = ℤˣ with c = ω = id and g = -1. -/
theorem OMA.solution : type_of% @OMA.S_mo_351910.main := by
  constructor
  · intro G A _ _ c ω _ hω
    constructor
    · intro g hg
      have h := hω g
      rw [hg] at h
      rw [pow_two]
      nth_rewrite 2 [h]
      exact mul_inv_cancel _
    · intro g
      rw [map_mul, hω, mul_inv_cancel]
  · refine ⟨ℤˣ, inferInstance, MonoidHom.id _, MonoidHom.id _, fun g => rfl, fun g => ?_, -1, rfl, by decide⟩
    simp
