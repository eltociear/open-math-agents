import OMAStatements.S_mo_470315
import Mathlib

/-- `g ↦ AddMonoidAlgebra.domCongr` of the additive automorphism `m ↦ g • m` -/
theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  refine ⟨{ toFun := fun g => AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)
            map_one' := ?_
            map_mul' := ?_ }, fun g m r => ?_⟩
  · ext <;> simp
  · intro g h
    ext <;> simp [mul_smul]
  · show AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)
      (AddMonoidAlgebra.single m r) = _
    rw [AddMonoidAlgebra.domCongr_single]
    rfl
