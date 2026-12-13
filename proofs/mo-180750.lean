import OMAStatements.S_mo_180750
import Mathlib

/-- Represent `φ` as `⟪v, ·⟫` by Riesz; then both sums equal `‖v‖ ^ 2` by Parseval. -/
theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  haveI : FiniteDimensional ℂ V := Module.Finite.of_basis u.toBasis
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hv : ∀ x, φ x = inner ℂ ((InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap φ)) x := by
    intro x
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  simp only [hv]
  rw [u.sum_sq_norm_inner_left, w.sum_sq_norm_inner_left]
