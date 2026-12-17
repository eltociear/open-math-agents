import OMAStatements.S_mo_208468
import Mathlib.Tactic

namespace OMA.P_mo_208468
open OMA.S_mo_208468

theorem key (μ lam : Weight) (hμ : IsDominantAlgebraic μ) (hc : IsCohomological μ lam)
    (hh : IsHolomorphicDS lam) : lam = Weight.add μ rho := by
  obtain ⟨a, b⟩ := μ
  obtain ⟨hμ1, hμ2⟩ := hμ
  obtain ⟨x, y⟩ := lam
  obtain ⟨_, ⟨sw, s1, s2⟩, hw⟩ := hc
  obtain ⟨⟨_, hgt⟩, hpos⟩ := hh
  simp only at hμ1 hμ2 hgt hpos
  simp only [Weight.add, rho, Weight.mk.injEq]
  cases sw <;> cases s1 <;> cases s2 <;>
    simp only [WeylC2.act, Weight.add, rho, Weight.mk.injEq] at hw <;> omega

theorem exists_ (μ : Weight) (hμ : IsDominantAlgebraic μ) :
    IsCohomological μ (Weight.add μ rho) ∧ IsHolomorphicDS (Weight.add μ rho) := by
  obtain ⟨a, b⟩ := μ
  obtain ⟨h1, h2⟩ := hμ
  simp only at h1 h2
  have hd : IsDiscreteSeriesParam (Weight.add ⟨a, b⟩ rho) := by
    simp only [IsDiscreteSeriesParam, IsRegularC2, Weight.add, rho]
    omega
  exact ⟨⟨hd, ⟨false, false, false⟩, rfl⟩, hd, by simp only [Weight.add, rho]; omega⟩

end OMA.P_mo_208468

/-- A Weyl element maps `lam` to `μ + ρ`, whose coordinates satisfy `a > b > 0`; checking the
eight elements of `W(C_2)` against `lam₁ > lam₂ > 0` forces `lam = μ + ρ`, and the Blattner
parameter is then computed directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  open OMA.S_mo_208468 OMA.P_mo_208468 in
  refine ⟨fun μ hμ => ⟨Weight.add μ rho, exists_ μ hμ, fun lam' h => key μ lam' hμ h.1 h.2⟩,
    fun μ lam hμ hc hh => ?_, fun lam hc hh => ?_⟩
  · have e := key μ lam hμ hc hh
    refine ⟨e, ?_⟩
    rw [e]
    simp only [blattnerParam, Weight.add, rho, rhoNMinusRhoC, Weight.mk.injEq]
    omega
  · have e := key ⟨0, 0⟩ lam (by simp [IsDominantAlgebraic]) hc hh
    rw [e]
    simp only [blattnerParam, Weight.add, rho, rhoNMinusRhoC, Weight.mk.injEq]
    omega
