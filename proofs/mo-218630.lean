import OMAStatements.S_mo_218630
import Mathlib

/-- Since x is injective, permAct σ x determines σ⁻¹ pointwise, so the action is free and the orbit map is injective, giving orbit size k!. -/
theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have hinj : ∀ (x : OMA.S_mo_218630.Conf M k),
      Function.Injective (fun σ : Equiv.Perm (Fin k) => OMA.S_mo_218630.permAct σ x) := by
    intro x σ τ h
    have h1 : ∀ i, σ⁻¹ i = τ⁻¹ i := fun i => x.2 (congrFun (congrArg Subtype.val h) i)
    exact inv_injective (Equiv.ext h1)
  have hone : ∀ x : OMA.S_mo_218630.Conf M k, OMA.S_mo_218630.permAct 1 x = x :=
    fun x => Subtype.ext (funext fun i => by simp [OMA.S_mo_218630.permAct])
  refine ⟨hone, fun σ τ x => Subtype.ext (funext fun i => by
      simp [OMA.S_mo_218630.permAct, mul_inv_rev, Equiv.Perm.mul_apply]),
    fun σ x h => ?_, fun x => ?_⟩
  · apply hinj x
    show OMA.S_mo_218630.permAct σ x = OMA.S_mo_218630.permAct 1 x
    rw [h, hone]
  · rw [Nat.card_range_of_injective (hinj x), Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
