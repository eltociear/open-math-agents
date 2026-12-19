import OMAStatements.S_wpc_langlands_functoriality
import Mathlib

namespace OMA.SolWpcLF

open OMA.S_wpc_langlands_functoriality

def D0 : FunctorialityData ℚ where
  Place := Unit
  AutomorphicH := Unit
  AutomorphicG := Empty
  DualH := Unit
  DualG := Unit
  lHom := fun x => x
  unramifiedH := fun _ _ => True
  unramifiedG := fun _ _ => True
  satakeH := fun _ _ => ()
  satakeG := fun _ _ => ()

end OMA.SolWpcLF

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) := by
  intro h
  obtain ⟨Pi, -⟩ := h OMA.SolWpcLF.D0 ()
  exact Pi.elim
