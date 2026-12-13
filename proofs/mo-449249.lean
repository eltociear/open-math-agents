import OMAStatements.S_mo_449249
import Mathlib

/-- at `x = 3` the integrand is at most `exp (-s / 2) / 4` on `(0, ∞)`, so the integral is at most `1 / 2` -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449249.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have hpt : ∀ s : ℝ, 0 < s →
      3 * Real.exp (-(3 + s) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3) ≤
        (1 / 4) * Real.exp ((-1 / 2) * s) := by
    intro s hs
    have hs0 : s ≠ 0 := hs.ne'
    have hQpos : 0 < Real.sqrt (2 * Real.pi * s ^ 3) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hQpos]
    have hsplit : Real.exp (-(3 + s) ^ 2 / (2 * s)) =
        Real.exp (-(9 / (2 * s))) * Real.exp (-3) * Real.exp ((-1 / 2) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have h1 : 3 / s ≤ Real.exp (3 / s) := by linarith [Real.add_one_le_exp (3 / s)]
    have h2 : (3 / s) ^ 3 ≤ Real.exp (3 / s) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    have h3' : Real.exp (3 / s) ^ 3 = Real.exp (9 / s) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h4 : Real.exp (-(9 / s)) * Real.exp (9 / s) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hE : Real.exp (-(9 / s)) ≤ s ^ 3 / 27 := by
      have h5 : Real.exp (-(9 / s)) * (3 / s) ^ 3 ≤ 1 := by
        calc Real.exp (-(9 / s)) * (3 / s) ^ 3 ≤ Real.exp (-(9 / s)) * Real.exp (9 / s) :=
              mul_le_mul_of_nonneg_left (h2.trans_eq h3') (Real.exp_pos _).le
          _ = 1 := h4
      have h6 : Real.exp (-(9 / s)) * (3 / s) ^ 3 = Real.exp (-(9 / s)) * 27 / s ^ 3 := by
        rw [div_pow]
        ring
      rw [h6, div_le_one (by positivity)] at h5
      linarith
    have hsq : Real.exp (-(9 / (2 * s))) * Real.exp (-(9 / (2 * s))) = Real.exp (-(9 / s)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hQ : 12 * Real.exp (-(9 / (2 * s))) ≤ Real.sqrt (2 * Real.pi * s ^ 3) := by
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      have hpi := Real.pi_gt_three
      have hs3 : 0 < s ^ 3 := by positivity
      calc (12 * Real.exp (-(9 / (2 * s)))) ^ 2 = 144 * Real.exp (-(9 / s)) := by
            rw [← hsq]
            ring
        _ ≤ 144 * (s ^ 3 / 27) := by linarith
        _ ≤ 2 * Real.pi * s ^ 3 := by nlinarith
    have he3 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hEh : 0 < Real.exp (-(9 / (2 * s))) := Real.exp_pos _
    have hA : Real.exp (-(9 / (2 * s))) * Real.exp (-3) ≤ Real.exp (-(9 / (2 * s))) :=
      mul_le_of_le_one_right hEh.le he3
    rw [hsplit]
    calc 3 * (Real.exp (-(9 / (2 * s))) * Real.exp (-3) * Real.exp ((-1 / 2) * s))
        = (3 * (Real.exp (-(9 / (2 * s))) * Real.exp (-3))) * Real.exp ((-1 / 2) * s) := by ring
      _ ≤ ((1 / 4) * Real.sqrt (2 * Real.pi * s ^ 3)) * Real.exp ((-1 / 2) * s) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 / 4 * Real.exp ((-1 / 2) * s) * Real.sqrt (2 * Real.pi * s ^ 3) := by ring
  have hint : MeasureTheory.Integrable (fun s : ℝ => (1 / 4) * Real.exp ((-1 / 2) * s))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    MeasureTheory.Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num) 0) (1 / 4)
  have hle : (1 : ℝ) ≤ ∫ s in Set.Ioi (0 : ℝ), (1 / 4) * Real.exp ((-1 / 2) * s) := by
    refine h3.symm.le.trans ?_
    refine MeasureTheory.integral_mono_of_nonneg ?_ hint ?_
    · refine Filter.Eventually.of_forall fun s => ?_
      show (0 : ℝ) ≤ 3 * Real.exp (-(3 + s) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3)
      positivity
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => hpt s hs)
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0] at hle
  norm_num at hle
