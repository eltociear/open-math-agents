import OMAStatements.S_mo_471361
import Mathlib
open OMA.S_mo_471361 in
/-- Expand the square for one direction; for the other take square roots in the algebraically closed field and solve for the coefficients. -/
theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl, rfl, rfl⟩
    by_cases hx : x = 0
    · subst hx; right; refine ⟨by ring, by ring, by ring⟩
    · left; refine ⟨pow_ne_zero 2 hx, by ring, by ring⟩
  · rintro (⟨ha, h1, h2⟩ | ⟨rfl, rfl, h⟩)
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self a
      have hx0 : x ≠ 0 := by rintro rfl; exact ha (by simpa using hx)
      subst hx
      refine ⟨x, b / (2 * x), (4 * (x * x) * c - b ^ 2) / (8 * (x * x) * x), by ring, ?_, ?_, ?_, ?_⟩
      · field_simp
      · field_simp; ring
      · have hd : d = b * (4 * (x * x) * c - b ^ 2) / (8 * (x * x) ^ 2) := by
          rw [eq_div_iff (by simp [hx0])]; linear_combination h1
        rw [hd]; field_simp
      · have he : e = (4 * (x * x) * c - b ^ 2) ^ 2 / (64 * (x * x) ^ 3) := by
          rw [eq_div_iff (by simp [hx0])]; linear_combination h2
        rw [he]; field_simp; ring_nf
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self c
      by_cases hc : c = 0
      · subst hc
        have hd : d = 0 := by simpa using h
        subst hd
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self e
        exact ⟨0, 0, z, by ring, by ring, by ring, by ring, by rw [hz]; ring⟩
      · have hy0 : y ≠ 0 := by rintro rfl; exact hc (by simpa using hy)
        subst hy
        refine ⟨0, y, d / (2 * y), by ring, by ring, by ring, ?_, ?_⟩
        · field_simp
        · field_simp
          linear_combination (-1 : K) * h
