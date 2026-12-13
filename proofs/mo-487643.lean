import OMAStatements.S_mo_487643
import Mathlib

/-- units of a finite field are cyclic of order `q - 1`; the regular representation on a `ZMod p`-basis embeds them in `GL_2` -/
theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  intro p _
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_units, GaloisField.card p 2 two_ne_zero]
  · have b :=
      Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2) (GaloisField.finrank p two_ne_zero)
    exact ⟨Units.map ((Algebra.leftMulMatrix b : GaloisField p 2 →ₐ[ZMod p] _) :
        GaloisField p 2 →* Matrix (Fin 2) (Fin 2) (ZMod p)),
      Units.map_injective (Algebra.leftMulMatrix_injective b)⟩
