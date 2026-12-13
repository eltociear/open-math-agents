import OMAStatements.S_mo_153495
import Mathlib.RingTheory.Localization.FractionRing

namespace OMA.P_mo_153495

theorem sep (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (a b : R)
    (h : ∀ n : ℕ, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) a =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) b) : a = b := by
  have h1 : a - b ∈ (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n : Ideal R) := by
    rw [Ideal.mem_iInf]
    intro n
    exact Ideal.Quotient.eq.mp (h n)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at h1
  exact sub_eq_zero.mp (by simpa using h1)

end OMA.P_mo_153495

/-- Krull intersection theorem gives separatedness, hence φ = id, and ψ = id by the universal property of the fraction field. -/
theorem OMA.solution : type_of% @OMA.S_mo_153495.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ _ a b h
    exact OMA.P_mo_153495.sep R a b (fun n => congrFun h n)
  · intro R _ _ _ φ h
    ext r
    exact OMA.P_mo_153495.sep R _ _ (fun n => h n r)
  · intro R _ _ _ _ φ ψ h hψ
    have hφ : φ = RingHom.id R := by
      ext r
      exact OMA.P_mo_153495.sep R _ _ (fun n => h n r)
    subst hφ
    exact IsLocalization.ringHom_ext (nonZeroDivisors R) (by simpa using hψ)
