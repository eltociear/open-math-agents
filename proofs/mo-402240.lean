import OMAStatements.S_mo_402240
import Mathlib

open OMA.S_mo_402240 in
/-- Direct inner-product computations for symmetry, isometry and involutivity; the determinant follows by identifying the map with the reflection in the hyperplane orthogonal to u, whose determinant is (-1)^1. -/
theorem OMA.solution : type_of% @OMA.S_mo_402240.main := by
  intro n u hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    show v - (2 * inner ℝ (-u) v) • (-u) = v - (2 * inner ℝ u v) • u
    rw [inner_neg_left]
    simp
  · intro v
    have hsq : ‖householder u v‖ ^ 2 = ‖v‖ ^ 2 := by
      show ‖v - (2 * inner ℝ u v) • u‖ ^ 2 = ‖v‖ ^ 2
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu, real_inner_comm u v]
      simp only [Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  · apply LinearMap.ext
    intro v
    show (v - (2 * inner ℝ u v) • u) - (2 * inner ℝ u (v - (2 * inner ℝ u v) • u)) • u = v
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    have e : (2 * (inner ℝ u v - 2 * inner ℝ u v * 1 ^ 2)) = -(2 * inner ℝ u v) := by ring
    rw [e, neg_smul]
    abel
  · have e : householder u = ((ℝ ∙ u)ᗮ).reflection.toLinearMap := by
      apply LinearMap.ext
      intro v
      show v - (2 * inner ℝ u v) • u = (ℝ ∙ u)ᗮ.reflection v
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
      simp only [RCLike.ofReal_real_eq_id, id, one_pow, div_one, neg_sub, two_smul, two_mul,
        add_smul]
    rw [e, Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hu0]
    simp
