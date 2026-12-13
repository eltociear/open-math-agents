import OMAStatements.S_mo_247923
import Mathlib

/-- `(1 + a p)(1 + b p) = 1 + (a + b + ab) p` for an idempotent `p`; every clause follows by matching coefficients. -/
theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  refine ⟨?_, ?_⟩
  · intro p hp hps
    have key : ∀ a b : ℂ, (1 + a • p) * (1 + b • p) = 1 + (a + b + a * b) • p := by
      intro a b
      simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hp]
      module
    intro f
    refine ⟨?_, ?_, ?_⟩
    · simp [f]
    · intro z w
      show 1 + (z * w - 1) • p = (1 + (z - 1) • p) * (1 + (w - 1) • p)
      rw [key]
      congr 2
      ring
    · intro z hz
      have hs : star (f z) = 1 + (star z - 1) • p := by
        simp only [f, star_add, star_one, star_smul, star_sub, hps]
      rw [hs]
      show (1 + (star z - 1) • p) * (1 + (z - 1) • p) = 1 ∧
        (1 + (z - 1) • p) * (1 + (star z - 1) • p) = 1
      rw [key, key]
      have e1 : star z - 1 + (z - 1) + (star z - 1) * (z - 1) = 0 := by linear_combination hz
      have e2 : z - 1 + (star z - 1) + (z - 1) * (star z - 1) = 0 := by linear_combination hz
      rw [e1, e2]
      simp
  · intro p q hp hq hpq hqp z
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hpq,
      smul_add, smul_zero]
    abel
