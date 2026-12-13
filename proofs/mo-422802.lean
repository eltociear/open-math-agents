import OMAStatements.S_mo_422802
import Mathlib

namespace OMA.P_mo_422802

open OMA.S_mo_422802

lemma key {d : ℕ} (χ : (Fin d → ℝ) → ℝ) (hχ : ContDiff ℝ 2 χ) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (μ ν : Fin d) (x : Fin d → ℝ) :
    partialD μ (fun y => f y + partialD ν χ y) x =
      partialD μ f x + fderiv ℝ (fderiv ℝ χ) x (Pi.single μ 1) (Pi.single ν 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)).differentiableAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ χ y (Pi.single ν 1))
      ((fderiv ℝ (fderiv ℝ χ) x).flip (Pi.single ν 1)) x := by
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single ν (1:ℝ)) x)
    simpa using this
  have h2 : HasFDerivAt (fun y => f y + fderiv ℝ χ y (Pi.single ν 1))
      (fderiv ℝ f x + (fderiv ℝ (fderiv ℝ χ) x).flip (Pi.single ν 1)) x :=
    HasFDerivAt.add ((hf.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt h1
  unfold partialD
  rw [h2.fderiv]
  rfl

end OMA.P_mo_422802

open OMA.S_mo_422802 OMA.P_mo_422802 in
/-- The gauge term contributes the second derivative of χ in both orders, which cancel by Schwarz symmetry; antisymmetry is immediate. -/
theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  refine ⟨?_, by unfold fieldStrength; ring⟩
  have k1 := key χ hχ (A ν) (hA ν) μ ν x
  have k2 := key χ hχ (A μ) (hA μ) ν μ x
  have hs := (hχ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have e := hs.eq (Pi.single μ 1) (Pi.single ν 1)
  show partialD μ (fun y => A ν y + partialD ν χ y) x -
      partialD ν (fun y => A μ y + partialD μ χ y) x = partialD μ (A ν) x - partialD ν (A μ) x
  rw [k1, k2, e]; ring
