import OMAStatements.S_mo_499928
import Mathlib

namespace OMA.P_mo_499928

open OMA.S_mo_499928

/-- The Rayleigh quotient set is bounded below by zero. -/
theorem bdd {V : Type} [AddCommGroup V] [Module ℝ V] (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ha : ∀ v : V, 0 ≤ a v v) (hb : ∀ v : V, v ≠ 0 → 0 < b v v) (S : Submodule ℝ V) :
    BddBelow {r : ℝ | ∃ v ∈ S, v ≠ 0 ∧ r = a v v / b v v} := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, _, hv, rfl⟩
  exact div_nonneg (ha v) (hb v hv).le

end OMA.P_mo_499928

open OMA.P_mo_499928 OMA.S_mo_499928 in
/-- The quotient sets are bounded below by 0, so the infimum is antitone in the subspace, and an eigenvector u has Rayleigh quotient exactly μ. -/
theorem OMA.solution : type_of% @OMA.S_mo_499928.main := by
  intro V _ _ a b ha hb
  have mono : ∀ (S₁ S₂ : Submodule ℝ V), S₁ ≤ S₂ → (∃ v ∈ S₁, v ≠ 0) →
      rayleighInf a b S₂ ≤ rayleighInf a b S₁ := by
    intro S₁ S₂ h12 ⟨v, hv, hv0⟩
    unfold rayleighInf
    have hne : {r : ℝ | ∃ v ∈ S₁, v ≠ 0 ∧ r = a v v / b v v}.Nonempty :=
      ⟨a v v / b v v, v, hv, hv0, rfl⟩
    apply csInf_le_csInf (bdd a b ha hb S₂) hne
    rintro r ⟨w, hw, hw0, rfl⟩
    exact ⟨w, h12 hw, hw0, rfl⟩
  refine ⟨fun S hS => mono S ⊤ le_top hS, mono, ?_⟩
  intro S u μ hu hu0 h
  unfold rayleighInf
  apply csInf_le (bdd a b ha hb S)
  refine ⟨u, hu, hu0, ?_⟩
  rw [h u hu, mul_div_assoc, div_self (hb u hu0).ne', mul_one]
