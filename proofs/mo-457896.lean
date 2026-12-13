import OMAStatements.S_mo_457896
import Mathlib

/-- conjugation by a unitary is a star ring automorphism with inverse conjugation by its adjoint -/
theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  have h1 : star (u : A) * (u : A) = 1 := u.2.1
  have h2 : (u : A) * star (u : A) = 1 := u.2.2
  have h1' : ∀ y : A, star (u : A) * ((u : A) * y) = y := fun y => by
    rw [← mul_assoc, h1, one_mul]
  have h2' : ∀ y : A, (u : A) * (star (u : A) * y) = y := fun y => by
    rw [← mul_assoc, h2, one_mul]
  refine ⟨{ toFun := fun x => (u : A) * x * star (u : A)
            invFun := fun x => star (u : A) * x * (u : A)
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            map_add' := ?_
            map_star' := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro x
    simp only [mul_assoc, h1, h1', mul_one]
  · intro x
    simp only [mul_assoc, h2, h2', mul_one]
  · intro x y
    simp only [mul_assoc, h1']
  · intro x y
    simp only [mul_add, add_mul]
  · intro x
    simp only [star_mul, star_star, mul_assoc]
