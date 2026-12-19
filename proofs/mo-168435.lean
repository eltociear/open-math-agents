import OMAStatements.S_mo_168435
import Mathlib

open scoped NNReal

namespace OMA.P_mo_168435

theorem key (t x : ℝ) (r : ℝ≥0) (h : 0 ≤ t + x ^ 2) :
    (OMA.S_mo_168435.flowTime t x r + (x + r) ^ 2).toNNReal = (t + x ^ 2).toNNReal + r := by
  have e : OMA.S_mo_168435.flowTime t x r + (x + r) ^ 2 = t + x ^ 2 + r := by
    unfold OMA.S_mo_168435.flowTime; ring
  rw [e]
  apply NNReal.eq
  rw [NNReal.coe_add, Real.coe_toNNReal _ h, Real.coe_toNNReal _ (by positivity)]

end OMA.P_mo_168435

/-- Along the characteristic through (t,x), flowTime + (x+r)² = t + x² + r, so the sheared equation
at (t,x) is literally the transport equation at s = t + x²; every s ≥ 0 arises with t = s − x². -/
theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro Ω m P _ F B _ _ _ y
  constructor
  · intro hT t x h
    have hf : (fun r : ℝ≥0 => OMA.S_mo_168435.shear y (OMA.S_mo_168435.flowTime t x r) (x + r)) =
        (fun r : ℝ≥0 => y ((t + x ^ 2).toNNReal + r) (x + r)) := by
      funext r
      unfold OMA.S_mo_168435.shear
      rw [OMA.P_mo_168435.key t x r h]
    rw [hf]
    exact hT _ x
  · intro hS s x
    have h : 0 ≤ ((s : ℝ) - x ^ 2) + x ^ 2 := by simp
    have hs := hS ((s : ℝ) - x ^ 2) x h
    have e : ((s : ℝ) - x ^ 2 + x ^ 2).toNNReal = s := by simp
    have hf : (fun r : ℝ≥0 => OMA.S_mo_168435.shear y
        (OMA.S_mo_168435.flowTime ((s : ℝ) - x ^ 2) x r) (x + r)) =
        (fun r : ℝ≥0 => y (s + r) (x + r)) := by
      funext r
      unfold OMA.S_mo_168435.shear
      rw [OMA.P_mo_168435.key _ x r h, e]
    rw [hf, e] at hs
    exact hs
