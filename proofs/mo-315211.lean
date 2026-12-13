import OMAStatements.S_mo_315211
import Mathlib

open CategoryTheory in
/-- the unique map is `h ↦ β c (h, 𝟙 c)` -/
theorem OMA.solution : type_of% @OMA.S_mo_315211.main := by
  intro C _ a c X β hβ
  refine ⟨fun h => β c (h, 𝟙 c), ?_, ?_⟩
  · intro b f g
    have h1 := hβ b c f g (𝟙 c)
    simpa using h1
  · intro u hu
    funext h
    have h1 := hu c h (𝟙 c)
    simpa using h1
