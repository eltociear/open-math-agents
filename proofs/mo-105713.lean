import OMAStatements.S_mo_105713
open UpperHalfPlane MatrixGroups ModularForm

/-- T_1 = id satisfies the Hecke coefficient formula, and on the 2-dimensional space M_12 its characteristic polynomial (X - 1)^2 is not separable. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105713.main) := by
  intro h
  have hT : OMA.S_mo_105713.IsHecke 12 1 (1 : Module.End ℂ (ModularForm 𝒮ℒ 12)) := by
    intro f m
    simp
  have hs := h 12 1 one_pos 1 hT
  rw [LinearMap.charpoly_one] at hs
  have hr : Module.finrank ℂ (ModularForm 𝒮ℒ 12) = 2 := by
    apply Module.finrank_eq_of_rank_eq
    have := ModularForm.dimension_level_one 12 ⟨6, rfl⟩
    simpa [Nat.ModEq] using this
  rw [hr] at hs
  have hu : ¬ IsUnit (Polynomial.X - 1 : Polynomial ℂ) := by
    simpa using Polynomial.not_isUnit_X_sub_C (1 : ℂ)
  exact absurd (hs.of_pow hu two_ne_zero).2 (by norm_num)
