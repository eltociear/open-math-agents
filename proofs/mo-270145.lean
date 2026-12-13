import OMAStatements.S_mo_270145
import Mathlib

open CategoryTheory CategoryTheory.Limits in
/-- Disproof: in a preadditive category the identity and the zero natural transformation of the identity functor coincide only if every identity morphism is zero, i.e. every object is a zero object. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270145.main) := by
  rintro ⟨C, _, _, ⟨X, hX⟩, hs⟩
  apply hX
  rw [IsZero.iff_id_eq_zero]
  have h := hs.elim (𝟙 (𝟭 C)) { app := fun _ => 0 }
  have h2 := congrArg (fun α => α.app X) h
  simpa using h2
