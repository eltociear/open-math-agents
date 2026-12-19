import OMAStatements.S_mo_185406
import Mathlib
namespace OMA.P_mo_185406
open Real

theorem coeff_id (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..π, x * cos (n * x) = (cos (n * π) - 1) / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt
      (fun x => x * sin (n * x) / n + cos (n * x) / (n : ℝ) ^ 2) (x * cos (n * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have hs := (Real.hasDerivAt_sin (n * x)).comp x h1
    have hc := (Real.hasDerivAt_cos (n * x)).comp x h1
    have := (((hasDerivAt_id x).mul hs).div_const (n : ℝ)).add (hc.div_const ((n : ℝ) ^ 2))
    refine this.congr_deriv ?_
    simp only [Function.comp, id]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, zero_add,
    Real.sin_nat_mul_pi]
  ring

end OMA.P_mo_185406

open Real in
/-- Two integrations by parts give n²·coeff g n = O(1) for C² g, but n·coeff id n = -2/n for odd n, so n²·coeff g n = -2n is unbounded. -/
theorem OMA.solution : type_of% @OMA.S_mo_185406.main := by
  rintro ⟨g, hg, hcoef⟩
  have hg1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have gd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have g1d : Differentiable ℝ (deriv g) := hg1.differentiable (by norm_num)
  have g2c : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (g2c.continuousOn (s := Set.Icc 0 π))
  set K := |deriv g π| + |deriv g 0| + M * π
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K < 2 * (2 * m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt K
    exact ⟨m, by linarith⟩
  set n := 2 * m + 1 with hndef
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hodd : Odd n := ⟨m, rfl⟩
  have hcos : cos (n * π) = -1 := by rw [Real.cos_nat_mul_pi, hodd.neg_one_pow]
  -- integration by parts for g
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt
      (fun x => g x * sin (n * x) / n + deriv g x * cos (n * x) / (n : ℝ) ^ 2)
      (g x * cos (n * x) + deriv (deriv g) x * cos (n * x) / (n : ℝ) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have hs := (Real.hasDerivAt_sin (n * x)).comp x h1
    have hc := (Real.hasDerivAt_cos (n * x)).comp x h1
    have := (((gd x).hasDerivAt.mul hs).div_const (n : ℝ)).add
      (((g1d x).hasDerivAt.mul hc).div_const ((n : ℝ) ^ 2))
    refine this.congr_deriv ?_
    simp only [Function.comp]
    field_simp
    ring
  have hcn : Continuous fun x : ℝ => cos (n * x) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hg.continuous.mul hcn).add ((g2c.mul hcn).div_const _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f := fun y => g y * cos (n * y))
    (g := fun y => deriv (deriv g) y * cos (n * y) / (n : ℝ) ^ 2)
    ((hg.continuous.mul hcn).intervalIntegrable _ _)
    (((g2c.mul hcn).div_const _).intervalIntegrable _ _), intervalIntegral.integral_div] at hI
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_div,
    Real.sin_nat_mul_pi, hcos] at hI
  have hc := hcoef n hn
  simp only [OMA.S_mo_185406.coeff] at hc
  rw [OMA.P_mo_185406.coeff_id n hn, hcos] at hc
  set J := ∫ x in (0 : ℝ)..π, deriv (deriv g) x * cos (n * x)
  have hJ : ‖J‖ ≤ M * |π - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le pi_pos.le] at hx
    rw [norm_mul]
    calc ‖deriv (deriv g) x‖ * ‖cos (n * x)‖ ≤ M * 1 := by
          apply mul_le_mul (hM x ⟨hx.1.le, hx.2⟩) (by simpa using abs_cos_le_one _)
            (norm_nonneg _)
          exact (norm_nonneg _).trans (hM 0 ⟨le_rfl, pi_pos.le⟩)
      _ = M := mul_one M
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos] at hJ
  -- combine: n^2 * coeff = -2 n
  have key : (-(2 : ℝ)) * n = -deriv g π - deriv g 0 - J := by
    rw [hc] at hI
    field_simp at hI
    linear_combination hI
  have h1 := le_abs_self (deriv g π)
  have h2 := le_abs_self (deriv g 0)
  have h3 := le_abs_self J
  have hK : K = |deriv g π| + |deriv g 0| + M * π := rfl
  have hnR : (n : ℝ) = 2 * m + 1 := by rw [hndef]; push_cast; ring
  rw [hnR] at key
  linarith
