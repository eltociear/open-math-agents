import OMAStatements.S_mo_437711
import Mathlib

/-- Each part is immediate from the definition of the coordinate permutation and of the product topology. -/
theorem OMA.solution : type_of% @OMA.S_mo_437711.main := by
  intro n X E _ _ _
  have hc : ∀ σ : Equiv.Perm (Fin n), Continuous (OMA.S_mo_437711.permAction (X := X) σ) :=
    fun σ => continuous_pi fun i => continuous_apply _
  refine ⟨fun x => ?_, fun σ τ x => ?_, hc, fun h σ p hp => ?_, fun h σ => ?_⟩
  · funext i
    simp [OMA.S_mo_437711.permAction]
  · funext i
    simp [OMA.S_mo_437711.permAction, mul_inv_rev]
  · exact h σ p.2 (congrArg Prod.snd hp)
  · exact ((hc σ).comp continuous_fst).prodMk ((h σ).comp continuous_snd)
