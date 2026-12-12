import OMAStatements.S_mo_280826
import Mathlib

/-- The Galois group acts faithfully on the `natDegree f` roots in the splitting field, so it embeds in a symmetric group of order `(natDegree f)!`. -/
theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  intro F _ f hf
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits f⟩
  have hinj := Polynomial.Gal.galActionHom_injective f f.SplittingField
  have h1 : Nat.card f.Gal ∣ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
    Subgroup.card_dvd_of_injective _ hinj
  have hc : Nat.card (f.rootSet f.SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact Polynomial.card_rootSet_eq_natDegree hf (Polynomial.SplittingField.splits f)
  rw [Nat.card_perm, hc] at h1
  exact h1
