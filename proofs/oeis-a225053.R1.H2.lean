import OMAReductions.R_oeis_a225053_R1
import Mathlib

/-!
# A225053: `e ^ e ^ e` is not an integer

Interval arithmetic. `Real.exp_one_near_20` pins `e` to `[2.718281828459045, 2.718281828459046]`. With `x = e - 2`,
the degree-12 Taylor bound `Real.exp_bound` gives `exp x ∈ [2.0509063726081, 2.0509063726935]`, hence
`e ^ e = e ^ 2 * exp x ∈ [15.154262240855, 15.154262241487]`. With `y = e ^ e - 15`, the degree-10 Taylor bound gives
`exp y ∈ [1.1667968284593, 1.1667968291969]`, so `e ^ e ^ e = e ^ 15 * exp y` lies strictly between `3814279` and
`3814280`.
-/

namespace OMA.A225053H2

open OMA.S_oeis_a225053

lemma not_int {r : ℝ} {k : ℤ} (h1 : (k : ℝ) < r) (h2 : r < k + 1) (z : ℤ) : r ≠ z := by
  rintro rfl
  have a : k < z := by exact_mod_cast h1
  have b : z < k + 1 := by exact_mod_cast h2
  omega

lemma e_bounds : (2.718281828459045 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.718281828459046 := by
  have h := Real.exp_one_near_20
  rw [abs_le] at h
  constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]

lemma ee_bounds : (15.154262240855 : ℝ) < Real.exp (Real.exp 1) ∧ Real.exp (Real.exp 1) < 15.154262241487 := by
  obtain ⟨e0, e1⟩ := e_bounds
  set x := Real.exp 1 - 2 with hx
  have hx0 : (0.718281828459045 : ℝ) < x := by rw [hx]; linarith
  have hx1 : x < (0.718281828459046 : ℝ) := by rw [hx]; linarith
  have z0 : (0 : ℝ) ≤ 0.718281828459045 := by norm_num
  have habs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.exp_bound habs (n := 12) (by norm_num)
  rw [abs_of_pos (show (0:ℝ) < x by linarith)] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at hb
  norm_num at hb
  rw [abs_le] at hb
  obtain ⟨hl, hu⟩ := hb
  have a2 : (0.718281828459045 : ℝ) ^ 2 < x ^ 2 := by gcongr
  have b2 : x ^ 2 < (0.718281828459046 : ℝ) ^ 2 := by gcongr
  have a3 : (0.718281828459045 : ℝ) ^ 3 < x ^ 3 := by gcongr
  have b3 : x ^ 3 < (0.718281828459046 : ℝ) ^ 3 := by gcongr
  have a4 : (0.718281828459045 : ℝ) ^ 4 < x ^ 4 := by gcongr
  have b4 : x ^ 4 < (0.718281828459046 : ℝ) ^ 4 := by gcongr
  have a5 : (0.718281828459045 : ℝ) ^ 5 < x ^ 5 := by gcongr
  have b5 : x ^ 5 < (0.718281828459046 : ℝ) ^ 5 := by gcongr
  have a6 : (0.718281828459045 : ℝ) ^ 6 < x ^ 6 := by gcongr
  have b6 : x ^ 6 < (0.718281828459046 : ℝ) ^ 6 := by gcongr
  have a7 : (0.718281828459045 : ℝ) ^ 7 < x ^ 7 := by gcongr
  have b7 : x ^ 7 < (0.718281828459046 : ℝ) ^ 7 := by gcongr
  have a8 : (0.718281828459045 : ℝ) ^ 8 < x ^ 8 := by gcongr
  have b8 : x ^ 8 < (0.718281828459046 : ℝ) ^ 8 := by gcongr
  have a9 : (0.718281828459045 : ℝ) ^ 9 < x ^ 9 := by gcongr
  have b9 : x ^ 9 < (0.718281828459046 : ℝ) ^ 9 := by gcongr
  have a10 : (0.718281828459045 : ℝ) ^ 10 < x ^ 10 := by gcongr
  have b10 : x ^ 10 < (0.718281828459046 : ℝ) ^ 10 := by gcongr
  have a11 : (0.718281828459045 : ℝ) ^ 11 < x ^ 11 := by gcongr
  have b11 : x ^ 11 < (0.718281828459046 : ℝ) ^ 11 := by gcongr
  have a12 : (0.718281828459045 : ℝ) ^ 12 < x ^ 12 := by gcongr
  have b12 : x ^ 12 < (0.718281828459046 : ℝ) ^ 12 := by gcongr
  norm_num at a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10 a11 b11 a12 b12
  have elo : (2.0509063726081 : ℝ) < Real.exp x := by linarith
  have ehi : Real.exp x < (2.0509063726935 : ℝ) := by linarith
  have split : Real.exp (Real.exp 1) = Real.exp 1 * Real.exp 1 * Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add, hx]; ring_nf
  have p0 : (0 : ℝ) < 2.718281828459045 := by norm_num
  rw [split]
  constructor
  · calc (15.154262240855 : ℝ) < 2.718281828459045 * 2.718281828459045 * 2.0509063726081 := by norm_num
      _ < Real.exp 1 * Real.exp 1 * Real.exp x := by gcongr
  · calc Real.exp 1 * Real.exp 1 * Real.exp x < 2.718281828459046 * 2.718281828459046 * 2.0509063726935 := by
          gcongr
      _ < (15.154262241487 : ℝ) := by norm_num

lemma eee_bounds : (3814279 : ℝ) < Real.exp (Real.exp (Real.exp 1)) ∧
    Real.exp (Real.exp (Real.exp 1)) < 3814280 := by
  obtain ⟨e0, e1⟩ := e_bounds
  obtain ⟨f0, f1⟩ := ee_bounds
  set y := Real.exp (Real.exp 1) - 15 with hy
  have hy0 : (0.154262240855 : ℝ) < y := by rw [hy]; linarith
  have hy1 : y < (0.154262241487 : ℝ) := by rw [hy]; linarith
  have z0 : (0 : ℝ) ≤ 0.154262240855 := by norm_num
  have habs : |y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.exp_bound habs (n := 10) (by norm_num)
  rw [abs_of_pos (show (0:ℝ) < y by linarith)] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at hb
  norm_num at hb
  rw [abs_le] at hb
  obtain ⟨hl, hu⟩ := hb
  have a2 : (0.154262240855 : ℝ) ^ 2 < y ^ 2 := by gcongr
  have b2 : y ^ 2 < (0.154262241487 : ℝ) ^ 2 := by gcongr
  have a3 : (0.154262240855 : ℝ) ^ 3 < y ^ 3 := by gcongr
  have b3 : y ^ 3 < (0.154262241487 : ℝ) ^ 3 := by gcongr
  have a4 : (0.154262240855 : ℝ) ^ 4 < y ^ 4 := by gcongr
  have b4 : y ^ 4 < (0.154262241487 : ℝ) ^ 4 := by gcongr
  have a5 : (0.154262240855 : ℝ) ^ 5 < y ^ 5 := by gcongr
  have b5 : y ^ 5 < (0.154262241487 : ℝ) ^ 5 := by gcongr
  have a6 : (0.154262240855 : ℝ) ^ 6 < y ^ 6 := by gcongr
  have b6 : y ^ 6 < (0.154262241487 : ℝ) ^ 6 := by gcongr
  have a7 : (0.154262240855 : ℝ) ^ 7 < y ^ 7 := by gcongr
  have b7 : y ^ 7 < (0.154262241487 : ℝ) ^ 7 := by gcongr
  have a8 : (0.154262240855 : ℝ) ^ 8 < y ^ 8 := by gcongr
  have b8 : y ^ 8 < (0.154262241487 : ℝ) ^ 8 := by gcongr
  have a9 : (0.154262240855 : ℝ) ^ 9 < y ^ 9 := by gcongr
  have b9 : y ^ 9 < (0.154262241487 : ℝ) ^ 9 := by gcongr
  have a10 : (0.154262240855 : ℝ) ^ 10 < y ^ 10 := by gcongr
  have b10 : y ^ 10 < (0.154262241487 : ℝ) ^ 10 := by gcongr
  norm_num at a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10
  have elo : (1.1667968284593 : ℝ) < Real.exp y := by linarith
  have ehi : Real.exp y < (1.1667968291969 : ℝ) := by linarith
  have split : Real.exp (Real.exp (Real.exp 1)) = Real.exp 1 ^ 15 * Real.exp y := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hy]; ring_nf
  have p0 : (0 : ℝ) < 2.718281828459045 := by norm_num
  rw [split]
  constructor
  · calc (3814279 : ℝ) < (2.718281828459045 : ℝ) ^ 15 * 1.1667968284593 := by norm_num
      _ < Real.exp 1 ^ 15 * Real.exp y := by gcongr
  · calc Real.exp 1 ^ 15 * Real.exp y < (2.718281828459046 : ℝ) ^ 15 * 1.1667968291969 := by
          gcongr
      _ < 3814280 := by norm_num

end OMA.A225053H2

theorem OMA.solution : OMA.R_oeis_a225053_R1.H2 := by
  intro z
  have h : OMA.S_oeis_a225053.tower 3 = Real.exp (Real.exp (Real.exp 1)) := by
    simp [OMA.S_oeis_a225053.tower]
  rw [h]
  obtain ⟨a, b⟩ := OMA.A225053H2.eee_bounds
  exact OMA.A225053H2.not_int (k := 3814279) (by norm_num; linarith) (by norm_num; linarith) z
