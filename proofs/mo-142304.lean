import OMAStatements.S_mo_142304
import Mathlib

/-- Precomposition with an epimorphism is injective, and exactness with g epi makes g a cokernel of f, giving the factorization. -/
theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S hS hepi B
  refine ⟨fun h₁ h₂ h => ?_, fun k => ⟨fun hk => ⟨hS.desc k hk, hS.g_desc k hk⟩, ?_⟩⟩
  · exact (CategoryTheory.cancel_epi S.g).mp h
  · rintro ⟨h, rfl⟩
    rw [← CategoryTheory.Category.assoc, S.zero, CategoryTheory.Limits.zero_comp]
