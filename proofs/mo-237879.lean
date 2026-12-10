import OMAStatements.S_mo_237879
import Mathlib

open KaehlerDifferential in
theorem OMA.solution : type_of% @OMA.S_mo_237879.main := by
  intro A V F _ _ _ _ _ _ act pair geom h w l
  have hspan := KaehlerDifferential.span_range_derivation ℝ A
  have hw : w ∈ Submodule.span A (Set.range (D ℝ A)) := by
    rw [hspan]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [h, LinearEquiv.apply_symm_apply]
    simp [Module.Dual.eval]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply] at *
    rw [hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.smul_apply] at *
    rw [hx]
