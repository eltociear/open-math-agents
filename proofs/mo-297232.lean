import OMAStatements.S_mo_297232
import Mathlib.Tactic

namespace OMA.P_mo_297232
open OMA.S_mo_297232

theorem ext' {x y : ChowGr24} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h11 : x.c11 = y.c11) (h21 : x.c21 = y.c21) (h22 : x.c22 = y.c22) : x = y := by
  cases x; cases y; simp_all

end OMA.P_mo_297232

open OMA.S_mo_297232 OMA.P_mo_297232 in
/-- Componentwise ring identities, direct evaluation of Schubert products, unit Pluecker vectors, and the two explicit points (1,1,0,0,1,1), (1,-1,0,0,-1,1). -/
theorem OMA.solution : type_of% @OMA.S_mo_297232.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ext' <;>
      simp only [ChowGr24.add, ChowGr24.mul, schub1] <;> ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ext' <;>
      simp [ChowGr24.pow, ChowGr24.mul, ChowGr24.add, schub_s1, schub_s2, schub_s11,
        schub_s21, schub_s22, schub1]
  · intro c h
    have h1 := h ⟨1, 0, 0, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h2 := h ⟨0, 1, 0, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h3 := h ⟨0, 0, 1, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h4 := h ⟨0, 0, 0, 1, 0, 0⟩ (by simp [pluckerQuadric])
    have h5 := h ⟨0, 0, 0, 0, 1, 0⟩ (by simp [pluckerQuadric])
    have h6 := h ⟨0, 0, 0, 0, 0, 1⟩ (by simp [pluckerQuadric])
    simp only [linearForm, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4 h5 h6
    cases c
    simp_all
  · refine ⟨⟨1, 1, 0, 0, 1, 1⟩, ⟨1, -1, 0, 0, -1, 1⟩, by simp [pluckerQuadric],
      by simp [pluckerQuadric], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro a b ha hb h
      simp only [PluckerVec.mk.injEq] at h
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p h1 h2 h3
      simp [pluckerQuadric, h1, h2, h3]
    · intro p h1 h2 h3
      simp [pluckerQuadric, h1, h2, h3]
    · intro p h1 h2 h3 h4 h5 h6
      cases p
      simp_all
    · intro h
      have := congrArg ChowGr24.c2 h
      simp [ChowGr24.pow, ChowGr24.mul, schub_s1, schub_s2, schub1] at this
    · intro h
      have := congrArg ChowGr24.c11 h
      simp [ChowGr24.pow, ChowGr24.mul, schub_s1, schub_s11, schub1] at this
