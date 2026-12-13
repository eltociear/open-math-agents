import OMAStatements.S_mo_270154
import Mathlib

/-- The commutator with D + S splits as the commutator with D plus that with S, bounded by the triangle inequality and submultiplicativity; symmetry is preserved since the scalar is real. -/
theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  intro H _ _ D S a
  constructor
  · have e : (D + S) * a - a * (D + S) = (D * a - a * D) + (S * a - a * S) := by
      noncomm_ring
    rw [e]
    calc ‖(D * a - a * D) + (S * a - a * S)‖
        ≤ ‖D * a - a * D‖ + ‖S * a - a * S‖ := norm_add_le _ _
      _ ≤ ‖D * a - a * D‖ + (‖S * a‖ + ‖a * S‖) := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ ‖D * a - a * D‖ + (‖S‖ * ‖a‖ + ‖a‖ * ‖S‖) := by
          gcongr <;> exact norm_mul_le _ _
      _ = ‖D * a - a * D‖ + 2 * ‖S‖ * ‖a‖ := by ring
  · intro hD hS t x y
    rw [add_apply, add_apply, smul_apply, smul_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, hD x y, hS x y, Complex.conj_ofReal]
