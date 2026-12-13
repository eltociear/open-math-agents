import OMAStatements.S_mo_286455
import Mathlib

/-- Mathlib's Schur determinant formula, plus the explicit block inverse built from A' and S', checked blockwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_286455.main := by
  refine ⟨?_, ?_⟩
  · intro R _ m n _ _ _ _ A B C D _
    exact Matrix.det_fromBlocks₁₁ A B C D
  · intro R _ m n _ _ _ _ A A' B C D S' h1 h2 h3 h4
    have h1r : ∀ {k : Type} (Z : Matrix m k R), A * (A' * Z) = Z := by
      intro k Z; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    have hD1 : D * S' = 1 + C * (A' * (B * S')) := by
      rw [Matrix.sub_mul] at h3
      rw [← h3]; simp only [Matrix.mul_assoc]; abel
    have hD1r : ∀ {k : Type} (Z : Matrix n k R), D * (S' * Z) = Z + C * (A' * (B * (S' * Z))) := by
      intro k Z
      rw [← Matrix.mul_assoc, hD1, Matrix.add_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have hD2 : S' * D = 1 + S' * (C * (A' * B)) := by
      rw [Matrix.mul_sub] at h4
      rw [← h4]; simp only [Matrix.mul_assoc]; abel
    refine ⟨Matrix.fromBlocks (A' + A' * B * S' * C * A') (-(A' * B * S')) (-(S' * C * A')) S',
      ?_, ?_, Matrix.toBlocks_fromBlocks₂₂ _ _ _ _⟩
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, h1, h1r]
        abel
      · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, h1, h1r]
        abel
      · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, hD1r]
        abel
      · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, hD1]
        abel
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
        abel
      · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hD2, Matrix.mul_add,
          Matrix.mul_one]
        abel
      · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
        abel
      · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hD2]
        abel
