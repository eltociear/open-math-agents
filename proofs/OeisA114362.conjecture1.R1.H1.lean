import OMAReductions.R_OeisA114362_conjecture1_R1
import Mathlib

/-!
# OeisA114362.conjecture1 R1 H1

The Dirichlet series at a natural exponent greater than one is real and positive.
-/

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hs : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ n) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hn)
  refine ⟨?_, ?_⟩
  · rw [zeta_nat_eq_tsum_of_gt_one hn]
    have hsc : Summable (fun m : ℕ => 1 / (m : ℂ) ^ n) := by
      have h := Complex.summable_ofReal.mpr (Real.summable_one_div_nat_pow.mpr hn)
      simpa using h
    rw [hsc.tsum_eq_zero_add]
    simp [Complex.ofReal_tsum, hn0]
  · exact hs.tsum_pos (fun m => by positivity) 0 (by simp)
