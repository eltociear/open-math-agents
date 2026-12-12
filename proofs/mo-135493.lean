import OMAStatements.S_mo_135493
import Mathlib

/-- tensor the two isomorphisms and use `R ⊗ R ≃ R` -/
theorem OMA.solution : type_of% @OMA.S_mo_135493.main := by
  rintro R M N _ _ _ _ _ ⟨e1⟩ ⟨e2⟩
  exact ⟨(TensorProduct.congr e1 e2).trans (TensorProduct.lid R R)⟩
