import OMAReductions.R_OeisA114362_conjecture1_R1
import Mathlib

/-!
# OeisA114362.conjecture1 R1 H2

An even zeta value is a nonzero rational multiple of the corresponding power of pi.
-/

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have h := riemannZeta_two_mul_nat hn0
  have hz : riemannZeta (2 * n : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by
      have : (1 : ℝ) < 2 * (n : ℝ) := by
        have : (1 : ℝ) < n := by exact_mod_cast hn
        linarith
      simpa using this)
  refine ⟨(-1) ^ (n + 1) * 2 ^ (2 * n - 1) * bernoulli (2 * n) / (2 * n).factorial, ?_, ?_⟩
  · intro hc
    apply hz
    rw [h]
    have hb : bernoulli (2 * n) = 0 := by
      simpa [Nat.factorial_ne_zero] using hc
    simp [hb]
  · rw [h]
    push_cast
    ring
