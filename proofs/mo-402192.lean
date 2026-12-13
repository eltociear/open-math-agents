import OMAStatements.S_mo_402192
import Mathlib

/-- Currying one way and `TensorProduct.liftAddHom` the other way, checked on pure tensors. -/
theorem OMA.solution : type_of% @OMA.S_mo_402192.main := by
  intro A B C _ _ _
  refine ⟨{
    toFun := fun φ => AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => φ (a ⊗ₜ[ℤ] b))
        (fun b b' => by rw [TensorProduct.tmul_add, map_add]))
      (fun a a' => by
        ext b
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [TensorProduct.add_tmul, map_add])
    invFun := fun g => TensorProduct.liftAddHom g (fun r a b => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply])
    left_inv := fun φ => by
      apply AddMonoidHom.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    right_inv := fun g => by
      ext a b
      simp }, ?_⟩
  intro φ a b
  rfl
