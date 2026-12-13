import OMAStatements.S_mo_464512
import Mathlib

/-- expand the commutator with the Leibniz rule; the cross terms cancel -/
theorem OMA.solution : type_of% @OMA.S_mo_464512.main := by
  intro k A _ _ _ D₁ D₂ D₃ h1 h2
  have h1' : ∀ a b : A, D₁ (a * b) = D₁ a * b + a * D₁ b := h1
  have h2' : ∀ a b : A, D₂ (a * b) = D₂ a * b + a * D₂ b := h2
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [OMA.S_mo_464512.comm, LinearMap.sub_apply, LinearMap.comp_apply, h1', h2', map_add,
      sub_mul, mul_sub]
    abel
  · simp only [OMA.S_mo_464512.comm, sub_self]
  · ext a
    simp only [OMA.S_mo_464512.comm, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub, LinearMap.zero_apply]
    abel
