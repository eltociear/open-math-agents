import OMAStatements.S_mo_304781
import Mathlib

open OMA.S_mo_304781 in
/-- Every identity is a rational-function identity verified by field_simp and ring; positivity of traces uses b^2+c^2 ≥ 2bc. -/
theorem OMA.solution : type_of% @OMA.S_mo_304781.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ L ha hb hc
    obtain ⟨a, b, c⟩ := L
    simp only [frickePoly, lambdaToTrace] at *
    field_simp
    ring
  · intro L ha hb hc
    obtain ⟨a, b, c⟩ := L
    simp only [lambdaToTrace] at *
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (b - c), mul_pos ha ha]
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (c - a), mul_pos hb hb]
    · rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - b), mul_pos hc hc]
  · intro F _ L ha hb hc hP hs
    obtain ⟨a, b, c⟩ := L
    simp only [lambdaToTrace, mutateA1, mutateT1, LambdaTriple.mk.injEq, TraceTriple.mk.injEq] at *
    have hx : (a * a + b * b + c * c) / (b * c) ≠ 0 := div_ne_zero hs (mul_ne_zero hb hc)
    have hyz : ((a * a + b * b + c * c) / (c * a)) * ((a * a + b * b + c * c) / (c * a)) +
        ((a * a + b * b + c * c) / (a * b)) * ((a * a + b * b + c * c) / (a * b)) ≠ 0 := by
      have : ((a * a + b * b + c * c) / (c * a)) * ((a * a + b * b + c * c) / (c * a)) +
        ((a * a + b * b + c * c) / (a * b)) * ((a * a + b * b + c * c) / (a * b)) =
          (a * a + b * b + c * c) ^ 2 * (b * b + c * c) / (a ^ 2 * b ^ 2 * c ^ 2) := by
        field_simp <;> ring
      rw [this]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hs) hP) (by positivity)
    have hP' : (b * b + c * c) / a ≠ 0 := div_ne_zero hP ha
    have hP2 : b ^ 2 + c ^ 2 ≠ 0 := by rw [sq, sq]; exact hP
    have hs2 : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by rw [sq, sq, sq]; exact hs
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, trivial, trivial⟩, ⟨?_, trivial, trivial⟩⟩
    · field_simp <;> ring
    · field_simp <;> ring
    · field_simp <;> ring
    · field_simp
    · field_simp <;> ring
    · field_simp
    · field_simp
  · intro F _ L ha hb hc
    obtain ⟨a, b, c⟩ := L
    simp only [lambdaToTrace, shearFromLambda] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp <;> ring
    · field_simp <;> ring
    · field_simp <;> ring
  · intro F _ T hT
    obtain ⟨x, y, z⟩ := T
    simp only [frickePoly, dehnTwist1, TraceTriple.mk.injEq] at *
    refine ⟨by linear_combination hT, fun hy => ⟨trivial, trivial, ?_⟩⟩
    field_simp
    linear_combination -hT
  · intro F _ L ha hb hP
    obtain ⟨a, b, c⟩ := L
    simp only [mutateA1, mutateA2] at *
    have hP2 : b ^ 2 + c ^ 2 ≠ 0 := by rw [sq, sq]; exact hP
    field_simp
    ring
