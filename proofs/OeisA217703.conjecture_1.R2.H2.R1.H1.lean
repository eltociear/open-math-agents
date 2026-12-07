import OMAReductions.R_OeisA217703_conjecture_1_R2_H2_R1
import Mathlib

namespace OMA.A217703Lucas

open Polynomial OeisA217703

/-- The value of `S_n` reduced mod `p` at `x`. -/
noncomputable def u (p : ℕ) (x : ZMod p) (n : ℕ) : ZMod p :=
  ((polyS n).map (Int.castRingHom (ZMod p))).eval x

lemma u_zero (p : ℕ) (x : ZMod p) : u p x 0 = 1 := by
  simp [u, polyS]

lemma u_one (p : ℕ) (x : ZMod p) : u p x 1 = x := by
  simp [u, polyS]

lemma u_succ_succ (p : ℕ) (x : ZMod p) (k : ℕ) :
    u p x (k + 2) = (x + 2 * ((k : ZMod p) + 1) * ((k : ZMod p) + 1 + 1)) * u p x (k + 1) -
      ((k : ZMod p) + 1) ^ 4 * u p x k := by
  simp only [u]
  rw [show polyS (k + 2) = (Polynomial.X + Polynomial.C (2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1))) *
      polyS (k + 1) - Polynomial.C (((k : ℤ) + 1) ^ 4) * polyS k from rfl]
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_mul]

/-- Lucas-type step: `u (m p + r) = u (m p) * u r` for `r ≤ p`. -/
lemma u_mul_add (p : ℕ) (x : ZMod p) (m : ℕ) :
    ∀ r, r ≤ p → u p x (m * p + r) = u p x (m * p) * u p x r := by
  have hc : ((m * p : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    match r, ih with
    | 0, _ => simp [u_zero]
    | 1, _ =>
      rw [u_one]
      rcases Nat.eq_zero_or_pos (m * p) with h0 | hpos
      · rw [h0, u_zero, u_one]; ring
      · obtain ⟨j, hj⟩ : ∃ j, m * p = j + 1 := ⟨m * p - 1, by omega⟩
        rw [hj, show j + 1 + 1 = j + 2 by omega, u_succ_succ]
        have hj' : ((j : ZMod p) + 1) = 0 := by
          have := hc; rw [hj] at this; push_cast at this; exact this
        rw [hj']; ring
    | r + 2, ih =>
      have h1 := ih (r + 1) (by omega) (by omega)
      have h0 := ih r (by omega) (by omega)
      rw [show m * p + (r + 2) = (m * p + r) + 2 by omega, u_succ_succ,
        show m * p + r + 1 = m * p + (r + 1) by omega, h1, h0, u_succ_succ]
      have hc' : ((m * p + r : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [Nat.cast_add, hc, zero_add]
      rw [hc']; ring

lemma u_pow (p : ℕ) (x : ZMod p) : ∀ m, u p x (m * p) = u p x p ^ m := by
  intro m
  induction m with
  | zero => simp [u_zero]
  | succ m ih =>
    rw [show (m + 1) * p = m * p + p by ring, u_mul_add p x m p le_rfl, ih, pow_succ]

end OMA.A217703Lucas

open OMA.A217703Lucas in
theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R2_H2_R1.H1 := by
  intro p _ m r hr x
  have h := u_mul_add p x m r hr.le
  rw [u_pow] at h
  simpa [u] using h
