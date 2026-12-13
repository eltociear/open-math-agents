import OMAStatements.S_mo_368396
import Mathlib

namespace OMA.P_mo_368396

lemma key (φ : ℝ → ℝ) (hd : Differentiable ℝ φ) (hc : Continuous (deriv φ)) :
    ∫ x : ℝ, Set.indicator (Set.Ioo (0:ℝ) 1) (fun _ => (1:ℝ)) x * deriv φ x = φ 1 - φ 0 := by
  have h1 : (fun x : ℝ => Set.indicator (Set.Ioo (0:ℝ) 1) (fun _ => (1:ℝ)) x * deriv φ x) =
      Set.indicator (Set.Ioo (0:ℝ) 1) (deriv φ) := by
    funext x
    by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _)

end OMA.P_mo_368396

open OMA.P_mo_368396 in
/-- Zero extension E u = 1_(0,1) u is bounded (the pairing is φ(1) - φ(0), at most 2 in absolute value) but pairs with φ = sin to sin 1 ≠ 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368396.main) := by
  intro h
  have hb : ∃ M : ℝ, ∀ (φ : ℝ → ℝ),
      Differentiable ℝ φ → Continuous (deriv φ) → (∀ x : ℝ, |φ x| ≤ 1) →
      |∫ x : ℝ, Set.indicator (Set.Ioo (0:ℝ) 1) (fun _ => (1:ℝ)) x * deriv φ x| ≤ M := by
    refine ⟨2, fun φ hd hc hb => ?_⟩
    rw [key φ hd hc]
    have a0 := abs_le.1 (hb 0)
    have a1 := abs_le.1 (hb 1)
    rw [abs_le]
    constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]
  have hcs : Continuous (deriv Real.sin) := by
    rw [Real.deriv_sin]; exact Real.continuous_cos
  have h2 := h (fun u => Set.indicator (Set.Ioo (0:ℝ) 1) u)
    (fun u x hx => Set.indicator_of_mem hx u) hb Real.sin Real.differentiable_sin hcs
    Real.abs_sin_le_one
  have h3 := key Real.sin Real.differentiable_sin hcs
  have h4 : Real.sin 1 - Real.sin 0 = 0 := h3.symm.trans h2
  have h5 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  rw [Real.sin_zero] at h4
  linarith
