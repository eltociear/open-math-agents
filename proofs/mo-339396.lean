import OMAStatements.S_mo_339396
import Mathlib

/-- Expanding the square, the norm of T x + x squared is at least the norm of x squared because the cross term is nonnegative; injectivity follows by linearity. -/
theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T hT hpos
  have key : ∀ x : H, ‖x‖ ≤ ‖T x + x‖ := by
    intro x
    have h1 : ‖T x + x‖ ^ 2 = ‖T x‖ ^ 2 + 2 * (inner ℂ (T x) x).re + ‖x‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) (T x) x
    have h2 : 0 ≤ (inner ℂ (T x) x).re := by rw [hT x x]; exact hpos x
    have h3 : ‖x‖ ^ 2 ≤ ‖T x + x‖ ^ 2 := by nlinarith [sq_nonneg ‖T x‖]
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [norm_nonneg x, norm_nonneg (T x + x)]
  refine ⟨key, fun x y hxy => ?_⟩
  have hxy' : T x + x = T y + y := hxy
  have h := key (x - y)
  have h0 : T (x - y) + (x - y) = 0 := by
    rw [map_sub, show T x - T y + (x - y) = (T x + x) - (T y + y) by abel, hxy', sub_self]
  rw [h0, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
