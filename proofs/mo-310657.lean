import OMAStatements.S_mo_310657
import Mathlib

namespace OMA.P_mo_310657
open OMA.S_mo_310657

theorem quad_eq (x : Vec6) : quad71 x =
        x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 +
        x.2.2.2.1 * x.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1 +
        2 * (x.2.2.2.2.2 * x.2.2.2.2.2) +
        3 * ((x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) *
             (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2)) := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := x
  simp [quad71, matVec6, M71, weight71]
  ring

theorem image (y : Vec6) : (∃ x : Vec6, matVec6 M71 x = y) ↔ (∃ k : Int, phi71 y = 35 * k) := by
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := y
  constructor
  · rintro ⟨⟨x1, x2, x3, x4, x5, x6⟩, h⟩
    rw [← h]
    refine ⟨x1 + x2 + x3 + x4 + x5 + x6, ?_⟩
    simp [phi71, matVec6, M71, weight71]
    ring
  · rintro ⟨k, hk⟩
    simp only [phi71] at hk
    refine ⟨(y1 - 3 * k, y2 - 3 * k, y3 - 3 * k, y4 - 3 * k, y5 - 3 * k,
      16 * k - (y1 + y2 + y3 + y4 + y5)), ?_⟩
    simp only [matVec6, M71, weight71, Prod.mk.injEq]
    simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end OMA.P_mo_310657

open OMA.P_mo_310657 OMA.S_mo_310657 in
/-- Finite evaluation for the genus/Mazur/matrix identities, sum-of-squares form for positivity,
and the explicit preimage x = (y_i - 3k, 16k - Σ y_i) for the image lattice. -/
theorem OMA.solution : type_of% @OMA.S_mo_310657.main := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, fun x => ⟨quad_eq x, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨by decide, image⟩, ?_⟩
  · intro i j; cases i <;> cases j <;> rfl
  · rw [quad_eq]
    nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, mul_self_nonneg x.2.2.1,
      mul_self_nonneg x.2.2.2.1, mul_self_nonneg x.2.2.2.2.1, mul_self_nonneg x.2.2.2.2.2,
      mul_self_nonneg (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2)]
  · rw [quad_eq]
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := x
    simp only
    constructor
    · intro h
      have n1 := mul_self_nonneg x1
      have n2 := mul_self_nonneg x2
      have n3 := mul_self_nonneg x3
      have n4 := mul_self_nonneg x4
      have n5 := mul_self_nonneg x5
      have n6 := mul_self_nonneg x6
      have nS := mul_self_nonneg (x1 + x2 + x3 + x4 + x5 + x6)
      have h1 : x1 * x1 = 0 := by linarith
      have h2 : x2 * x2 = 0 := by linarith
      have h3 : x3 * x3 = 0 := by linarith
      have h4 : x4 * x4 = 0 := by linarith
      have h5 : x5 * x5 = 0 := by linarith
      have h6 : x6 * x6 = 0 := by linarith
      simp only [mul_self_eq_zero] at h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6; rfl
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      ring
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide
  · intro i v; cases i <;> rfl
