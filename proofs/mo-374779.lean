import OMAStatements.S_mo_374779
import Mathlib

/-- Schroeder-Bernstein for the first and last parts, Cantor's theorem for the power set, and the identity equivalence for irreflexivity. -/
theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β
    constructor
    · rintro ⟨⟨f⟩, ⟨g⟩⟩
      exact Function.Embedding.antisymm f g
    · rintro ⟨e⟩
      exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  · intro α
    refine ⟨⟨⟨fun a => {a}, Set.singleton_injective⟩⟩, ⟨fun e => ?_⟩⟩
    exact Function.cantor_surjective e e.surjective
  · intro α h
    exact h.2.false (Equiv.refl α)
  · rintro α β ⟨⟨f⟩, hf⟩ ⟨⟨g⟩, _⟩
    obtain ⟨e⟩ := Function.Embedding.antisymm f g
    exact hf.false e
