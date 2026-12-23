import OMAStatements.S_mo_350709
/-- Take conjugate transposes of the product and use Hermitian-ness of A and P. -/
theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro n A P hA hP
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hP, Matrix.mul_assoc]
