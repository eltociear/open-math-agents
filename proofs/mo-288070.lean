import OMAStatements.S_mo_288070
import Mathlib

open LaurentPolynomial OMA.S_mo_288070 in
/-- Explicit factorisation `A = [[T, -t], [1, 0]]`, `B = [[1, 0], [T⁻¹, t]]`; the lattice clauses are integer arithmetic on `b (b - a)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_288070.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have h00 : (T 1 : ℂ[T;T⁻¹]) * T (-1) = 1 := by
      rw [← T_add]
      simp
    refine ⟨!![T 1, C (-t); C 1, C 0], !![C 1, C 0; T (-1), C t], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j n hn
      fin_cases i <;> fin_cases j
      · show (T 1 : ℂ[T;T⁻¹]).coeff n = 0
        rw [T_apply, if_neg (by omega)]
      · show (C (-t) : ℂ[T;T⁻¹]).coeff n = 0
        rw [C_apply, if_neg (by omega)]
      · show (C 1 : ℂ[T;T⁻¹]).coeff n = 0
        rw [C_apply, if_neg (by omega)]
      · show (C 0 : ℂ[T;T⁻¹]).coeff n = 0
        rw [C_apply, if_neg (by omega)]
    · intro i j n hn
      fin_cases i <;> fin_cases j
      · show (C 1 : ℂ[T;T⁻¹]).coeff n = 0
        rw [C_apply, if_neg (by omega)]
      · show (C 0 : ℂ[T;T⁻¹]).coeff n = 0
        rw [C_apply, if_neg (by omega)]
      · show (T (-1) : ℂ[T;T⁻¹]).coeff n = 0
        rw [T_apply, if_neg (by omega)]
      · show (C t : ℂ[T;T⁻¹]).coeff n = 0
        rw [C_apply, if_neg (by omega)]
    · exact ⟨t, ht, by simp⟩
    · exact ⟨t, ht, by simp⟩
    · apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · show (T 1 : ℂ[T;T⁻¹]) * T (-1) + C (-t) * 0 = C 1
        rw [h00, mul_zero, add_zero, map_one]
      · show (T 1 : ℂ[T;T⁻¹]) * C t + C (-t) * T 1 = C 0
        rw [map_neg, map_zero]
        ring
      · show (C 1 : ℂ[T;T⁻¹]) * T (-1) + C 0 * 0 = T (-1)
        rw [map_one, one_mul, mul_zero, add_zero]
      · show (C 1 : ℂ[T;T⁻¹]) * C t + C 0 * T 1 = C t
        rw [map_one, map_zero, one_mul, zero_mul, add_zero]
  · rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hne, hind⟩ hneg
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    have hneg' : a * b + b * a - 2 * b * b < 0 := hneg
    have hab : a < b := by
      by_contra h
      rw [not_lt] at h
      nlinarith [mul_nonneg hb' (sub_nonneg.mpr h)]
    rcases hind (0, 1) (a, b - 1) ⟨le_refl 0, zero_le_one⟩
      ⟨ha', show (0 : ℤ) ≤ b - 1 by omega⟩
      (Prod.ext (show a = 0 + a by ring) (show b = 1 + (b - 1) by ring)) with h | h
    · simp at h
    · rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [Prod.mk.injEq]
      omega
  · intro φ hf he
    have h1 := hf (0, 1) (0, 1)
    have h2 := (he (0, 1)).mpr ⟨le_refl 0, zero_le_one⟩
    generalize φ (0, 1) = p at h1 h2
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, hb⟩ := h2
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    have h1' : a * b + b * a - 2 * b * b = -2 := by
      have : interF2 (a, b) (a, b) = a * b + b * a - 2 * b * b := rfl
      rw [← this, h1]
      rfl
    have hb1 : b * (b - a) = 1 := by nlinarith
    have hbe : b = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hb1 with h | h
      · exact h
      · omega
    subst hbe
    have hae : a = 0 := by linarith
    subst hae
    rfl
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    show 0 ≤ a * b + b * a
    nlinarith [mul_nonneg ha' hb']
