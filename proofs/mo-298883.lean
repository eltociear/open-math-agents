import OMAStatements.S_mo_298883
import Mathlib

/-- The power rule follows by induction from the commutation relation, the Fourier swap computations are direct, and on polynomials it is the product rule for X * p. -/
theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  refine ⟨?_, ?_⟩
  · intro A _ x d h
    refine ⟨fun n => ?_, ?_, ?_⟩
    · induction n with
      | zero => simpa using h
      | succ n ih =>
        have key : d * x ^ (n + 1 + 1) - x ^ (n + 1 + 1) * d
            = (d * x ^ (n + 1) - x ^ (n + 1) * d) * x + x ^ (n + 1) * (d * x - x * d) := by
          simp only [pow_succ x (n + 1), mul_sub, sub_mul, mul_assoc]
          abel
        rw [key, ih, h, mul_one, mul_assoc, ← pow_succ]
        push_cast
        simp only [add_mul, one_mul]
    · show x * (-d) - (-d) * x = 1
      rw [← h]
      noncomm_ring
    · simp [OMA.S_mo_298883.fourierSwap]
  · intro R _
    refine LinearMap.ext fun p => ?_
    simp [OMA.S_mo_298883.mulX, Polynomial.derivative_mul]
