import OMAStatements.S_mo_479371
import Mathlib

open scoped TensorProduct in
/-- Leibniz rule: a factor from `I` moves across the tensor and dies in `P ⧸ I` -/
theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have key : ∀ (a : P) (ω : KaehlerDifferential R P), a ∈ I →
      (a • ω) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
    intro a ω ha
    have h0 : a • (1 : P ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [TensorProduct.smul_tmul, h0, TensorProduct.tmul_zero]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, TensorProduct.add_tmul, key a _ ha, key b _ hb, add_zero]
    · intro x y hx hy
      rw [map_add, TensorProduct.add_tmul, hx, hy, add_zero]
  · intro p a ha
    rw [Derivation.leibniz, TensorProduct.add_tmul, key a _ ha, add_zero,
      TensorProduct.smul_tmul']
