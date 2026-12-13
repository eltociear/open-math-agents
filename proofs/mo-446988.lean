import OMAStatements.S_mo_446988
import Mathlib

/-- Translation by `Q` is a homeomorphism, so it maps the component of `x` onto the component of `Q + x`. -/
theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  intro G _ _ _ P
  have key : ∀ Q x : G, (fun y => Q + y) '' connectedComponent x = connectedComponent (Q + x) := by
    intro Q x
    have h := (Homeomorph.addLeft Q).image_connectedComponentIn (Set.mem_univ x)
    rw [Set.image_univ, (Homeomorph.addLeft Q).surjective.range_eq, connectedComponentIn_univ,
      connectedComponentIn_univ] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [key, add_zero]
  · rw [key, add_zero, connectedComponent_eq_iff_mem]
  · constructor
    · intro h
      have h0 := h 0
      rw [key, add_zero, connectedComponent_eq_iff_mem] at h0
      exact h0
    · intro hP x
      rw [key, connectedComponent_eq_iff_mem]
      have h0 := key x 0
      rw [add_zero] at h0
      rw [← h0]
      exact ⟨P, hP, add_comm x P⟩
