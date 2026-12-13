import OMAStatements.S_mo_199774
import Mathlib

open OMA.S_mo_199774 in
/-- Functoriality of `PiTensorProduct.map` and `reindex`, checked on pure tensors. -/
theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold diagAction
    exact PiTensorProduct.map_id
  · intro g₁ g₂
    unfold diagAction
    exact PiTensorProduct.map_comp _ _
  · apply PiTensorProduct.ext
    ext v
    simp [permAction, PiTensorProduct.reindex_tprod, Equiv.Perm.one_def]
  · intro σ τ
    apply PiTensorProduct.ext
    ext v
    simp [permAction, PiTensorProduct.reindex_tprod, Equiv.Perm.mul_def]
  · intro g σ
    apply PiTensorProduct.ext
    ext v
    simp [permAction, diagAction, PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]
