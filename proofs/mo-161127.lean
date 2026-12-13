import OMAStatements.S_mo_161127
import Mathlib

namespace OMA.P_mo_161127

theorem key (G : ℝ → ℝ) (h : ∀ x, G (Real.pi - x) = - G x) :
    ∫ x in (0 : ℝ)..Real.pi, G x = 0 := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) G Real.pi
  simp only [h, intervalIntegral.integral_neg, sub_self, sub_zero] at h1
  linarith

end OMA.P_mo_161127

/-- Signs of K follow from the sign of cos; the Gauss–Bonnet integrand simplifies to an expression odd under x ↦ π - x, so its integral over [0, π] vanishes. -/
theorem OMA.solution : type_of% @OMA.S_mo_161127.main := by
  intro r r' r'' κ_g K
  have hr : ∀ x : ℝ, 0 < 2 + Real.cos x := fun x => by linarith [Real.neg_one_le_cos x]
  have hq : ∀ x : ℝ, 0 < (2 + Real.cos x) * (1 + (-Real.sin x) ^ 2) ^ 2 :=
    fun x => mul_pos (hr x) (by positivity)
  refine ⟨fun x => ?_, ?_, ?_, fun x h0 h1 => ?_, fun x h0 h1 => ?_, ?_⟩
  · show 1 ≤ 2 + Real.cos x
    linarith [Real.neg_one_le_cos x]
  · show |(-Real.sin 0)| / ((2 + Real.cos 0) * Real.sqrt (1 + (-Real.sin 0) ^ 2)) = 0
    simp
  · show |(-Real.sin Real.pi)| / ((2 + Real.cos Real.pi) * Real.sqrt (1 + (-Real.sin Real.pi) ^ 2)) = 0
    simp
  · show 0 < -(-Real.cos x) / ((2 + Real.cos x) * (1 + (-Real.sin x) ^ 2) ^ 2)
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    exact div_pos (by linarith) (hq x)
  · show -(-Real.cos x) / ((2 + Real.cos x) * (1 + (-Real.sin x) ^ 2) ^ 2) < 0
    have hc : Real.cos x < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith [Real.pi_pos])
    exact div_neg_of_neg_of_pos (by linarith) (hq x)
  · have hG : ∀ x : ℝ, K x * (2 * Real.pi * r x * Real.sqrt (1 + (r' x) ^ 2))
        = 2 * Real.pi * Real.cos x * Real.sqrt (1 + Real.sin x ^ 2)
          / (1 + Real.sin x ^ 2) ^ 2 := by
      intro x
      have h2 : (2 + Real.cos x) ≠ 0 := (hr x).ne'
      have h3 : (1 + Real.sin x ^ 2) ≠ 0 := by positivity
      show -(-Real.cos x) / ((2 + Real.cos x) * (1 + (-Real.sin x) ^ 2) ^ 2)
        * (2 * Real.pi * (2 + Real.cos x) * Real.sqrt (1 + (-Real.sin x) ^ 2)) = _
      rw [neg_sq, neg_neg]
      field_simp
    simp only [hG]
    exact OMA.P_mo_161127.key _ (fun x => by
      simp only [Real.cos_pi_sub, Real.sin_pi_sub]
      ring)
