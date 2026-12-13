import OMAStatements.S_mo_485341
import Mathlib

/-- The open set of maps sending two distinct points a, b both to a contains a constant map but no injective map. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485341.main) := by
  rintro ⟨X, _, _, _, hd⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hopen : IsOpen {f : X → X | f a = a ∧ f b = a} := by
    have h1 : IsOpen ((fun f : X → X => f a) ⁻¹' ({a} : Set X)) :=
      (isOpen_discrete ({a} : Set X)).preimage (continuous_apply a)
    have h2 : IsOpen ((fun f : X → X => f b) ⁻¹' ({a} : Set X)) :=
      (isOpen_discrete ({a} : Set X)).preimage (continuous_apply b)
    exact h1.inter h2
  obtain ⟨f, ⟨hf1, hf2⟩, hbij⟩ := hd.inter_open_nonempty _ hopen ⟨fun _ => a, rfl, rfl⟩
  exact hab (hbij.1 (hf1.trans hf2.symm))
