import OMAStatements.S_mo_405567
import Mathlib

/-- Cantor's diagonal argument, plus the fact that image under an equivalence is inverted by image under its inverse. -/
theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have key : ∀ (α : Type) (f : α → Set α), {a : α | a ∉ f a} ∉ Set.range f := by
    rintro α f ⟨a, ha⟩
    have h : a ∈ f a ↔ a ∈ {a : α | a ∉ f a} := by rw [ha]
    by_cases hh : a ∈ f a
    · exact (h.1 hh) hh
    · exact hh (h.2 hh)
  refine ⟨key, fun α f hf => key α f (hf _), fun α => ⟨fun e => key α e (e.surjective _)⟩, ?_⟩
  intro α β j
  refine ⟨⟨fun S => ?_, fun T => ?_⟩, ⟨fun s => ?_, fun s => ?_⟩⟩
  · exact Equiv.symm_image_image j S
  · exact Equiv.image_symm_image j T
  · rw [Sym2.map_map]; simp
  · rw [Sym2.map_map]; simp
