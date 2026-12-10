import OMAStatements.S_mo_335535
import Mathlib

namespace OMA.Pre335535
open Quaternion

theorem norm_one_of (w : ℍ[ℝ]) (h : w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = 1) : ‖w‖ = 1 := by
  have h1 : ‖w‖ * ‖w‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h]
  exact (mul_self_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg w])

theorem exists_w (v : ℍ[ℝ]) :
    ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ w ∉ Submodule.span ℝ ({1, v} : Set ℍ[ℝ]) := by
  by_cases h : v.imJ = 0 ∧ v.imK = 0
  · refine ⟨⟨0, 0, 1, 0⟩, norm_one_of _ (by norm_num), ?_⟩
    intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have hJ := congrArg QuaternionAlgebra.imJ hab
    simp [h.1] at hJ
  · refine ⟨⟨0, 1, 0, 0⟩, norm_one_of _ (by norm_num), ?_⟩
    intro hmem
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have hI := congrArg QuaternionAlgebra.imI hab
    have hJ := congrArg QuaternionAlgebra.imJ hab
    have hK := congrArg QuaternionAlgebra.imK hab
    simp at hI hJ hK
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hI
    exact h ⟨by simpa [hb] using hJ, by simpa [hb] using hK⟩

end OMA.Pre335535

open OMA.Pre335535 Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_335535.main := by
  intro v hv q hq hsub
  have hWc : IsClosed ((Submodule.span ℝ ({1, v} : Set ℍ[ℝ])) : Set ℍ[ℝ]) :=
    Submodule.closed_of_finiteDimensional _
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    exact zero_ne_one hq
  have hC : IsClosed ((fun x : ℍ[ℝ] => q⁻¹ * x) ⁻¹' ((Submodule.span ℝ ({1, v} : Set ℍ[ℝ])) : Set ℍ[ℝ])) :=
    hWc.preimage (by fun_prop)
  have hrange : (Set.range fun t : ℝ => q * NormedSpace.exp (t • v)) ⊆
      (fun x : ℍ[ℝ] => q⁻¹ * x) ⁻¹' ((Submodule.span ℝ ({1, v} : Set ℍ[ℝ])) : Set ℍ[ℝ]) := by
    rintro _ ⟨t, rfl⟩
    change q⁻¹ * (q * NormedSpace.exp (t • v)) ∈ Submodule.span ℝ ({1, v} : Set ℍ[ℝ])
    rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul,
      Quaternion.exp_of_re_eq_zero _ (by simp [hv])]
    apply Submodule.add_mem
    · have : ((Real.cos ‖t • v‖ : ℝ) : ℍ[ℝ]) = Real.cos ‖t • v‖ • (1 : ℍ[ℝ]) := by
        ext <;> simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hcl := hC.closure_subset_iff.mpr hrange
  obtain ⟨w, hw1, hwW⟩ := exists_w v
  have hp : q * w ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, hq, hw1, mul_one]
  have h := hcl (hsub hp)
  change q⁻¹ * (q * w) ∈ Submodule.span ℝ ({1, v} : Set ℍ[ℝ]) at h
  rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul] at h
  exact hwW h
