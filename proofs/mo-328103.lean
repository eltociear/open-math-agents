import OMAStatements.S_mo_328103
import Mathlib

/-- Submultiplicativity of the norm and monotonicity of log give subadditivity; the linear bound follows by induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a ha
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖a ^ n‖ := fun n hn => norm_pos_iff.mpr (ha n hn)
  have h1 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Real.log ‖a ^ (m + n)‖ ≤ Real.log ‖a ^ m‖ + Real.log ‖a ^ n‖ := by
    intro m n hm hn
    rw [← Real.log_mul (hpos m hm).ne' (hpos n hn).ne']
    apply Real.log_le_log (hpos _ (by omega))
    rw [pow_add]
    exact norm_mul_le _ _
  refine ⟨h1, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h2 := h1 n 1 hn le_rfl
    rw [pow_one] at h2
    push_cast
    linarith
