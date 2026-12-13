import OMAStatements.S_mo_313906
import Mathlib

/-- Expand the Jordan product; star reverses products and all identities are linear combinations of monomials. -/
theorem OMA.solution : type_of% @OMA.S_mo_313906.main := by
  intro A _ _ _ _ x y
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    unfold OMA.S_mo_313906.jmul
    rw [IsSelfAdjoint] at *
    rw [star_smul, star_add, star_mul, star_mul, hx, hy, star_trivial, add_comm]
  · unfold OMA.S_mo_313906.jmul
    rw [add_comm]
  · simp only [OMA.S_mo_313906.jmul, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add,
      smul_smul, mul_assoc]
    module
