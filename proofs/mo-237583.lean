import OMAStatements.S_mo_237583
import Mathlib

/-- Compare `k`-dimensions for the first half; the second half is Mathlib's `distribBaseChange`. -/
theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  refine ⟨?_, ?_⟩
  · intro k _ A _ _ _ X Y _ _ _ _ _ _ hA hX hY
    refine ⟨fun e => ?_⟩
    have h := e.finrank_eq
    simp only [Module.finrank_tensorProduct] at h
    have h2 : Module.finrank k A * (Module.finrank k A * Module.finrank k X * Module.finrank k Y) =
        1 * (Module.finrank k A * Module.finrank k X * Module.finrank k Y) := by
      rw [one_mul]
      calc _ = Module.finrank k A * Module.finrank k X * (Module.finrank k A * Module.finrank k Y) := by ring
        _ = Module.finrank k A * (Module.finrank k X * Module.finrank k Y) := h
        _ = _ := by ring
    have hpos : 0 < Module.finrank k A * Module.finrank k X * Module.finrank k Y := by positivity
    have h3 := Nat.eq_of_mul_eq_mul_right hpos h2
    omega
  · intro k _ A _ _ X Y _ _ _ _
    exact ⟨TensorProduct.AlgebraTensorModule.distribBaseChange k A X Y, fun a x y => rfl⟩
