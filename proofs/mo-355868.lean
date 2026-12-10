import OMAStatements.S_mo_355868
import Mathlib

namespace Pre0Mo355868
open OMA.S_mo_355868

theorem t3 : twoSegments ⟨3, le_refl 3⟩ := by
  unfold twoSegments incident
  decide

theorem t4 : twoSegments ⟨4, by norm_num⟩ := by
  unfold twoSegments incident
  decide

end Pre0Mo355868

theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨⟨3, le_refl 3⟩, ⟨4, by norm_num⟩, Pre0Mo355868.t3, Pre0Mo355868.t4, ?_⟩
  rintro ⟨ve, -, -⟩
  have := Fintype.card_congr ve
  simp at this
