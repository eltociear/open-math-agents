import OMAStatements.S_mo_258659
import Mathlib

open OMA.S_mo_258659 in
/-- Componentwise ring identities for the dual-number product, and direct group computations for the cocycle using φ ∘ σ = id. -/
theorem OMA.solution : type_of% @OMA.S_mo_258659.main := by
  constructor
  · intro B _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp only [dualMul, Prod.mk.injEq]
      constructor
      · rw [mul_assoc]
      · simp only [mul_add, add_mul, mul_assoc, add_assoc]
    · intro x
      constructor <;> simp [dualMul]
    · intro x y z
      simp only [dualMul, Prod.mk.injEq]
      constructor
      · rw [mul_add]
      · simp only [mul_add]; abel
    · intro x y z
      simp only [dualMul, Prod.mk.injEq]
      constructor
      · rw [add_mul]
      · simp only [add_mul]; abel
    · simp [dualMul]
  · intro G F _ _ φ σ hσ
    constructor
    · intro t a
      rw [MonoidHom.mem_ker]
      simp [cocycle, hσ]
    · intro t a b
      simp [cocycle, mul_assoc]
