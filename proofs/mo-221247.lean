import OMAStatements.S_mo_221247
import Mathlib

namespace OMA.P_mo_221247
open Filter
open scoped Topology

theorem L_expand {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (z : Fin g → ℂ) :
    L z = ∑ i, z i * L (fun j => if i = j then 1 else 0) := by
  conv_lhs => rw [pi_eq_sum_univ z]
  rw [map_sum]
  simp [smul_eq_mul]

end OMA.P_mo_221247

open Filter in
open scoped Topology in
/-- Along each curve arc W p, F ∘ arc vanishes near 0 so L (W p 0) = 0 by the chain rule; the W p 0 span, hence L = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_221247.main := by
  intro g _ P W D hW hspan hD F L hF hF0
  have hLv : ∀ p, L (W p 0) = 0 := by
    intro p
    have hderiv : HasDerivAt (OMA.S_mo_221247.arc W p) (W p 0) 0 :=
      ((hW p).integral_hasStrictDerivAt 0 0).hasDerivAt
    have harc0 : OMA.S_mo_221247.arc W p 0 = 0 := by
      simp [OMA.S_mo_221247.arc]
    have hFR : HasFDerivAt F (L.restrictScalars ℝ) (OMA.S_mo_221247.arc W p 0) := by
      rw [harc0]; exact hF.restrictScalars ℝ
    have hcomp : HasDerivAt (F ∘ OMA.S_mo_221247.arc W p) (L (W p 0)) 0 := by
      exact hFR.comp_hasDerivAt (0:ℝ) hderiv
    have htend : Tendsto (OMA.S_mo_221247.arc W p) (𝓝 0) (𝓝 0) := by
      have := hderiv.continuousAt.tendsto
      rwa [harc0] at this
    have hev : (F ∘ OMA.S_mo_221247.arc W p) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℂ) := by
      filter_upwards [htend.eventually hF0, hD p] with t h1 h2
      exact h1 h2
    have h0 : HasDerivAt (F ∘ OMA.S_mo_221247.arc W p) 0 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq hev
    exact hcomp.unique h0
  have hc := hspan (fun i => L (fun j => if i = j then 1 else 0)) (fun p => by
    rw [← OMA.P_mo_221247.L_expand]; exact hLv p)
  ext1 z
  rw [OMA.P_mo_221247.L_expand]
  simp [funext_iff] at hc
  simp [hc]
