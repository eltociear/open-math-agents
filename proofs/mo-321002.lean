import OMAStatements.S_mo_321002
import Mathlib

/-- the norm is multiplicative, and transitive in towers -/
theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  refine ⟨⟨(Units.map (Algebra.norm K : L →* K)).range, fun k => ?_⟩, fun x => ?_⟩
  · constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Units.ext hx⟩
  · refine ⟨Units.map (Algebra.norm E : L →* E) x, ?_⟩
    show Algebra.norm K (Algebra.norm E (x : L)) = Algebra.norm K (x : L)
    exact Algebra.norm_norm
