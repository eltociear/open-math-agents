import OMAStatements.S_mo_353500
import Mathlib

open OMA.S_mo_353500 in
/-- Componentwise computation in the semidirect product, using the two crossed-module (Peiffer) identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α h1 h2
  refine ⟨fun x y => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [tgt, h1, mul_assoc]
  · intro g1 g2
    ext <;> simp [idMor]
  · intro g
    simp [src, tgt, idMor]
  · intro a b c
    ext <;> simp [vcomp, mul_assoc]
  · intro a
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · ext <;> simp [vcomp, idMor]
    · ext <;> simp [vcomp, idMor, src]
    · simp [tgt, vinv, src]
    · ext <;> simp [vcomp, vinv, idMor, src]
    · ext <;> simp [vcomp, vinv, idMor, tgt]
  · intro a1 a2 b1 b2 hs ht
    simp only [src, tgt] at hs ht
    ext
    · simp [vcomp, hs, ht, h2, mul_assoc]
    · simp [vcomp]
