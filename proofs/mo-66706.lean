import OMAStatements.S_mo_66706
import Mathlib

open OMA.S_mo_66706 in
/-- u(x, y) = exp(-x) is L-harmonic, but its rotation exp(y) has drifted Laplacian 1 at the origin. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66706.main) := by
  intro h
  have d1 : ∀ x : ℝ, deriv (fun x'' : ℝ => Real.exp (-x'')) x = -Real.exp (-x) := by
    intro x
    have : HasDerivAt (fun x'' : ℝ => Real.exp (-x'')) (Real.exp (-x) * -1) x :=
      ((hasDerivAt_id' x).neg).exp
    rw [this.deriv]; ring
  have d1' : (fun x' : ℝ => deriv (fun x'' : ℝ => Real.exp (-x'')) x') =
      fun x' => -Real.exp (-x') := funext d1
  have d2 : ∀ x : ℝ, deriv (fun x' : ℝ => -Real.exp (-x')) x = Real.exp (-x) := by
    intro x
    have : HasDerivAt (fun x' : ℝ => -Real.exp (-x')) (-(Real.exp (-x) * -1)) x :=
      (((hasDerivAt_id' x).neg).exp).neg
    rw [this.deriv]; ring
  have hu : IsLHarmonicOnDisc (fun x _ => Real.exp (-x)) := by
    intro x y _
    show deriv (fun x' : ℝ => deriv (fun x'' : ℝ => Real.exp (-x'')) x') x +
      deriv (fun y' : ℝ => deriv (fun y'' : ℝ => Real.exp (-x)) y') y +
      deriv (fun x' : ℝ => Real.exp (-x')) x = 0
    rw [d1', d2, d1]
    simp
  have h0 := h _ hu 0 0 (by norm_num)
  have h1 : deriv (fun x' : ℝ => deriv (fun x'' : ℝ => Real.exp (-(-(0:ℝ)))) x') 0 +
      deriv (fun y' : ℝ => deriv (fun y'' : ℝ => Real.exp (-(-y''))) y') 0 +
      deriv (fun x' : ℝ => Real.exp (-(-(0:ℝ)))) 0 = 0 := h0
  simp at h1
