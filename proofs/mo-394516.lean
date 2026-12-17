import OMAStatements.S_mo_394516

namespace OMA.P_mo_394516
open OMA.S_mo_394516

def E {R : Type} [CommRing R] (a b : Fin 4) : Mat4 R :=
  fun i j => if i = a ∧ j = 0 then 1 else if i = b ∧ j = 1 then 1 else 0

end OMA.P_mo_394516

open OMA.S_mo_394516 OMA.P_mo_394516 in
/-- Each part is a polynomial identity checked by `ring` after unfolding; independence uses matrices with two unit rows. -/
theorem OMA.solution : type_of% @OMA.S_mo_394516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ A U hU i₁ i₂
    obtain ⟨hd, hl⟩ := hU
    have h00 := hd 0; have h11 := hd 1
    have h10 := hl 1 0 (by decide); have h20 := hl 2 0 (by decide)
    have h30 := hl 3 0 (by decide); have h21 := hl 2 1 (by decide)
    have h31 := hl 3 1 (by decide)
    simp only [flagMinor2, minor2, matMul, h00, h11, h10, h20, h30, h21, h31]
    ring
  · intro R _ A t i₁ i₂
    simp only [flagMinor2, minor2, matMul, diagMat]
    simp
    ring
  · intro R _ A B i₁ i₂
    simp only [flagMinor2, minor2, matMul]
    ring
  · intro R _ A
    simp only [flagMinor2, minor2]
    ring
  · intro R _ c01 c02 c03 c12 c13 c23 h
    have e01 := h (E 0 1); have e02 := h (E 0 2); have e03 := h (E 0 3)
    have e12 := h (E 1 2); have e13 := h (E 1 3); have e23 := h (E 2 3)
    simp [flagMinor2, minor2, E] at e01 e02 e03 e12 e13 e23
    exact ⟨e01, e02, e03, e12, e13, e23⟩
