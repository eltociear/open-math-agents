import OMAStatements.S_mo_117406
import Mathlib
open OMA.S_mo_117406

/-! `SampData` leaves the three predicates arbitrary, so take one problem that is in
`sampNP` but neither in `sampP` nor `sampNP`-complete. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117406.main) := by
  intro h
  have := h ⟨Unit, fun _ => True, fun _ => False, fun _ => False⟩ ⟨(), trivial⟩ () trivial
  simp at this
