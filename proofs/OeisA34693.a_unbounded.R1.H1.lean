import OMAReductions.R_OeisA34693_a_unbounded_R1

-- Credit: @eltociear
-- From n < 2^(L+1) and log 2 < 1, log n < L + 1 with L = log₂ n; the same argument for L + 1 gives log log n < log (L+1) < L' + 1; n ≥ 16 gives log n > 1, so 0 < log n · log log n < (L+1)(L'+1). If the ratios were bounded by B, taking C = ⌈B⌉₊ + 1 in the hypothesis gives a(n) > C·(L+1)(L'+1) > C·log n·log log n > B·log n·log log n ≥ a(n), a contradiction.

namespace EltQ_OeisA34693_a_unbounded_R1

open OeisA34693

theorem log_lt_succ_log2 (m : ℕ) (hm : 0 < m) : Real.log m < (Nat.log 2 m : ℝ) + 1 := by
  have hpow : (m : ℝ) < 2 ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have := Real.log_lt_log (by exact_mod_cast hm) hpow
  rw [Real.log_pow] at this
  push_cast at this
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem bridge : (∀ C : ℕ, ∃ n : ℕ, 16 ≤ n ∧
    C * ((Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 1) + 1)) < a n) →
    ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n))) := by
  intro h ⟨B, hB⟩
  obtain ⟨n, hn, hlt⟩ := h (⌈B⌉₊ + 1)
  have h1 := log_lt_succ_log2 n (by omega)
  have h2 := log_lt_succ_log2 (Nat.log 2 n + 1) (by omega)
  push_cast at h2
  have h16 : 1 < Real.log n := by
    have : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h16' : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9; linarith
  have h3 : Real.log (Real.log n) < (Nat.log 2 (Nat.log 2 n + 1) : ℝ) + 1 :=
    lt_trans (Real.log_lt_log (by linarith) h1) h2
  have h4 : 0 < Real.log (Real.log n) := Real.log_pos h16
  have hP : Real.log n * Real.log (Real.log n) <
      ((Nat.log 2 n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 n + 1) : ℝ) + 1) :=
    mul_lt_mul'' h1 h3 (by linarith) h4.le
  have hPpos : 0 < Real.log n * Real.log (Real.log n) := mul_pos (by linarith) h4
  have hlt' : ((⌈B⌉₊ : ℝ) + 1) * (((Nat.log 2 n : ℝ) + 1) *
      ((Nat.log 2 (Nat.log 2 n + 1) : ℝ) + 1)) < (a n : ℝ) := by exact_mod_cast hlt
  have hB' := hB ⟨n, rfl⟩
  simp only at hB'
  rw [div_le_iff₀ hPpos] at hB'
  have hc : B < (⌈B⌉₊ : ℝ) + 1 := by have := Nat.le_ceil B; linarith
  have hC0 : (0 : ℝ) ≤ (⌈B⌉₊ : ℝ) + 1 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hc hPpos, mul_le_mul_of_nonneg_left hP.le hC0]

end EltQ_OeisA34693_a_unbounded_R1

theorem OMA.solution : OMA.R_OeisA34693_a_unbounded_R1.H1 := EltQ_OeisA34693_a_unbounded_R1.bridge
