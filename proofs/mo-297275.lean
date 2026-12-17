import OMAStatements.S_mo_297275

namespace OMA.P_mo_297275
open OMA.S_mo_297275

theorem no_rel (r : FreeGroup (Fin 1)) : ¬ BraidRel 1 r := by
  intro h
  cases h with
  | commute i j h => omega
  | adjacent i j h => omega

noncomputable def toZ : Braid 1 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
    (by intro r hr; exact absurd hr (no_rel r))

theorem toZ_of : toZ (PresentedGroup.of (0 : Fin 1)) = Multiplicative.ofAdd (1 : ℤ) := by
  unfold toZ
  rw [PresentedGroup.toGroup.of]

theorem crosses : CrossesOnce ([((0 : Fin 1), true)] : List (Crossing 1)) := by
  unfold CrossesOnce
  decide

end OMA.P_mo_297275

/-- Disproof: on two strands the single positive crossing σ crosses each pair once, but σ² ≠ 1 since σ ↦ 1 ∈ ℤ. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have h2 := h 1 [((0 : Fin 1), true)] OMA.P_mo_297275.crosses
  have h3 := congrArg OMA.P_mo_297275.toZ h2
  simp only [OMA.S_mo_297275.braidOf, if_true, mul_one, map_pow, map_one,
    OMA.P_mo_297275.toZ_of] at h3
  revert h3
  decide
