import OMAStatements.S_mo_392309
import Mathlib

/-- geometric sum telescopes against `1 - α` and `α ^ n = 0` -/
theorem OMA.solution : type_of% @OMA.S_mo_392309.main := by
  intro R _ α n h
  have h1 : (1 - α) * (∑ i ∈ Finset.range n, α ^ i) = 1 := by
    rw [mul_neg_geom_sum, h, sub_zero]
  have h2 : (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 := by
    rw [geom_sum_mul_neg, h, sub_zero]
  refine ⟨⟨⟨1 - α, _, h1, h2⟩, rfl⟩, h1, h2, ?_⟩
  intro M _ _ m
  rw [h, zero_smul]
