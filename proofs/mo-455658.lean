import OMAStatements.S_mo_455658
import Mathlib

/-- If f m = 0 then 1 ⊗ m is killed by the injective base change, so some nonzero s kills m in the localization, and torsion-freeness gives m = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_455658.main := by
  intro R K M N _ _ _ _ _ _ _ _ _ _ f hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have h1 : LinearMap.baseChange K f ((1 : K) ⊗ₜ[R] m) = 0 := by
      rw [LinearMap.baseChange_tmul, hm, TensorProduct.tmul_zero]
    have h2 : (1 : K) ⊗ₜ[R] m = 0 := by
      apply hf
      rw [h1, map_zero]
    have h3 : TensorProduct.mk R K M 1 m = 0 := h2
    rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)] at h3
    obtain ⟨s, hs⟩ := h3
    have hreg : IsRegular (s : R) := IsRegular.of_ne_zero (nonZeroDivisors.ne_zero s.2)
    have hs' : (s : R) • m = (s : R) • (0 : M) := by
      rw [smul_zero]
      exact hs
    exact (Module.IsTorsionFree.isSMulRegular hreg) hs'
  exact ⟨hinj, LinearMap.ker_eq_bot.mpr hinj⟩
