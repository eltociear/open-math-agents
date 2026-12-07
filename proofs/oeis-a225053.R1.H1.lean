import OMAReductions.R_oeis_a225053_R1
import Mathlib

/-!
# A225053: `e` and `e ^ e` are not integers

`2 < e < 3` (`Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`). For `e ^ e = e ^ 2 * exp (e - 2)`,
`x = e - 2 ∈ [0.718, 0.719]` and the degree-6 Taylor bound `Real.exp_bound` gives
`2.05 < exp x < 2.052`, so `15 < e ^ e < 16`. A real strictly between consecutive integers is not
an integer.
-/

namespace OMA.A225053H1

open OMA.S_oeis_a225053

lemma not_int {r : ℝ} {k : ℤ} (h1 : (k : ℝ) < r) (h2 : r < k + 1) (z : ℤ) : r ≠ z := by
  rintro rfl
  have a : k < z := by exact_mod_cast h1
  have b : z < k + 1 := by exact_mod_cast h2
  omega

lemma tower_one : tower 1 = Real.exp 1 := by simp [tower]

lemma tower_two : tower 2 = Real.exp (Real.exp 1) := by simp [tower]

lemma exp_e_bounds : 15 < Real.exp (Real.exp 1) ∧ Real.exp (Real.exp 1) < 16 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  set x := Real.exp 1 - 2 with hx
  have hx1 : 0.7182818283 < x := by rw [hx]; linarith
  have hx2 : x < 0.7182818286 := by rw [hx]; linarith
  have habs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.exp_bound habs (n := 6) (by norm_num)
  have hxa : |x| = x := abs_of_pos (by linarith)
  rw [hxa] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at hb
  norm_num at hb
  rw [abs_le] at hb
  obtain ⟨hl, hu⟩ := hb
  have split : Real.exp (Real.exp 1) = Real.exp 1 * Real.exp 1 * Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add, hx]; ring_nf
  have x0 : (0 : ℝ) ≤ 0.7182818283 := by norm_num
  have a2 : (0.7182818283 : ℝ) ^ 2 < x ^ 2 := by gcongr
  have a3 : (0.7182818283 : ℝ) ^ 3 < x ^ 3 := by gcongr
  have a4 : (0.7182818283 : ℝ) ^ 4 < x ^ 4 := by gcongr
  have a5 : (0.7182818283 : ℝ) ^ 5 < x ^ 5 := by gcongr
  have b2 : x ^ 2 < (0.7182818286 : ℝ) ^ 2 := by gcongr
  have b3 : x ^ 3 < (0.7182818286 : ℝ) ^ 3 := by gcongr
  have b4 : x ^ 4 < (0.7182818286 : ℝ) ^ 4 := by gcongr
  have b5 : x ^ 5 < (0.7182818286 : ℝ) ^ 5 := by gcongr
  have b6 : x ^ 6 < (0.7182818286 : ℝ) ^ 6 := by gcongr
  have x6p : 0 ≤ x ^ 6 := by positivity
  norm_num at a2 a3 a4 a5 b2 b3 b4 b5 b6
  have elo : 2.05 < Real.exp x := by linarith
  have ehi : Real.exp x < 2.052 := by linarith
  rw [split]
  constructor <;> nlinarith [Real.exp_pos x]

end OMA.A225053H1

theorem OMA.solution : OMA.R_oeis_a225053_R1.H1 := by
  intro z
  constructor
  · rw [OMA.A225053H1.tower_one]
    exact OMA.A225053H1.not_int (k := 2) (by norm_num; linarith [Real.exp_one_gt_d9])
      (by norm_num; linarith [Real.exp_one_lt_d9]) z
  · rw [OMA.A225053H1.tower_two]
    obtain ⟨a, b⟩ := OMA.A225053H1.exp_e_bounds
    exact OMA.A225053H1.not_int (k := 15) (by norm_num; linarith) (by norm_num; linarith) z
