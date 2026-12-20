import OMAStatements.S_mo_184826
import Mathlib
open OMA.S_mo_184826 in
/-- Unfold the definitions; the last part forces y.1 = 0 and y.1 = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p q
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only [rel, invariants, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      rw [mul_sub, sub_eq_zero] at h
      exact h
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      rw [mul_sub, sub_eq_zero]
      exact h
  · intro R _ x z
    constructor
    · rintro ⟨⟨p1, p2⟩, h⟩
      simp only [invariants, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p2, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  · intro k _ _
    refine ⟨?_, ?_, ?_⟩
    · simp [mul2]
    · simp [mul2]
    · rintro ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, h1, h2, h3, h4⟩
      simp only [first, second, mul3, Prod.mk.injEq] at h1 h2 h3 h4
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨-, rfl⟩ := h2
      simp only [zero_mul, mul_zero, one_mul, zero_add] at h3 h4
      exact zero_ne_one (h3.2.symm.trans h4.2)
