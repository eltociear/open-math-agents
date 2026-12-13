import OMAStatements.S_mo_135526
import Mathlib

/-- Induction on `n`; the step is the three-term recurrence after clearing denominators. -/
theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n x y
  induction n with
  | zero =>
    simp [OMA.S_mo_135526.hermitePoly]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h2 : ∀ z : ℝ, OMA.S_mo_135526.hermitePoly (n + 1 + 1) z =
        2 * z * OMA.S_mo_135526.hermitePoly (n + 1) z -
          2 * ((n + 1 : ℕ) : ℝ) * OMA.S_mo_135526.hermitePoly n z := fun z => rfl
    rw [h2 x, h2 y, Nat.factorial_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
