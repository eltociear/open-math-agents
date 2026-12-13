import OMAStatements.S_mo_501090
import Mathlib

namespace OMA.P_mo_501090

open OMA.S_mo_501090

theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := by
  intro h
  have h' := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_exp, Circle.coe_one] at h'
  rw [Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- The parallel sphere `{(-1, 1)} × S²` in the complement. -/
noncomputable def incl : C(Sphere2, Complement) where
  toFun := fun x => ⟨((Circle.exp Real.pi, 1), x), fun h => exp_pi_ne_one (congrArg Prod.fst h)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _

/-- The projection of the complement to the sphere factor. -/
def retr : C(Complement, Sphere2) where
  toFun := fun p => p.1.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val

end OMA.P_mo_501090

open OMA.P_mo_501090 OMA.S_mo_501090 in
/-- Take a parallel copy {(-1,1)} × S² of the deleted sphere and the projection to S²; rotating the circle coordinate from -1 to 1 gives the homotopy to the deleted sphere, and the retraction transports homotopies back to S². -/
theorem OMA.solution : type_of% @OMA.S_mo_501090.main := by
  have hri : retr.comp incl = ContinuousMap.id Sphere2 := by
    ext x
    rfl
  refine ⟨incl, retr, hri, ?_, ?_, ?_⟩
  · refine ⟨{ toFun := fun p => ((Circle.exp (Real.pi * (1 - (p.1 : ℝ))), 1), p.2)
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · exact ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_const).prodMk
        continuous_snd
    · intro x
      simp [incl]
    · intro x
      simp [genSphere]
  · intro Y _ g₁ g₂ h
    have h' := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl retr) h
    rwa [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, hri, ContinuousMap.id_comp,
      ContinuousMap.id_comp] at h'
  · intro x₀ h
    have h' := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl retr) h
    rw [hri] at h'
    exact h'
