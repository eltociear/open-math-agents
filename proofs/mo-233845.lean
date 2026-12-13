import OMAStatements.S_mo_233845
import Mathlib

namespace OMA.P_mo_233845

open OMA.S_mo_233845

theorem part1 (A T : Type) [Ring A] [AddCommGroup T] [Module A T] :
    letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := homModule A T T
    Nonempty ((T →ₗ[A] T) ≃ₗ[(Module.End A T)ᵐᵒᵖ] (Module.End A T)ᵐᵒᵖ) ∧
      Module.Projective (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := by
  let : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := homModule A T T
  have e : (T →ₗ[A] T) ≃ₗ[(Module.End A T)ᵐᵒᵖ] (Module.End A T)ᵐᵒᵖ :=
    { toFun := fun φ => MulOpposite.op φ
      invFun := fun f => MulOpposite.unop f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨⟨e⟩, Module.Projective.of_equiv e.symm⟩

theorem part2 (A T X : Type) [Ring A] [AddCommGroup T] [Module A T] [AddCommGroup X]
    [Module A X] (m : ℕ) (i : X →ₗ[A] (Fin m → T)) (p : (Fin m → T) →ₗ[A] X)
    (h : p.comp i = LinearMap.id) :
    letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
    Module.Finite (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) ∧
      Module.Projective (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := by
  let : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
  let s : (Fin m → (Module.End A T)ᵐᵒᵖ) →ₗ[(Module.End A T)ᵐᵒᵖ] (T →ₗ[A] X) :=
    { toFun := fun g => p.comp (LinearMap.pi fun j => MulOpposite.unop (g j))
      map_add' := by
        intro g g'
        apply LinearMap.ext
        intro t
        show p (fun j => (MulOpposite.unop (g j + g' j)) t) =
          p (fun j => (MulOpposite.unop (g j)) t) + p (fun j => (MulOpposite.unop (g' j)) t)
        rw [← map_add]
        rfl
      map_smul' := by
        intro f g
        apply LinearMap.ext
        intro t
        rfl }
  let r : (T →ₗ[A] X) →ₗ[(Module.End A T)ᵐᵒᵖ] (Fin m → (Module.End A T)ᵐᵒᵖ) :=
    { toFun := fun φ j => MulOpposite.op ((LinearMap.proj j).comp (i.comp φ))
      map_add' := by
        intro φ ψ
        funext j
        apply MulOpposite.unop_injective
        apply LinearMap.ext
        intro t
        show (i (φ t + ψ t)) j = (i (φ t)) j + (i (ψ t)) j
        rw [map_add]
        rfl
      map_smul' := by
        intro f φ
        funext j
        rfl }
  have hsr : s.comp r = LinearMap.id := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro t
    show p (fun j => (i (φ t)) j) = φ t
    exact LinearMap.congr_fun h (φ t)
  exact ⟨Module.Finite.of_surjective s (fun φ => ⟨r φ, LinearMap.congr_fun hsr φ⟩),
    Module.Projective.of_split r s hsr⟩

end OMA.P_mo_233845

open OMA.P_mo_233845 in
/-- Hom(T,T) is the regular module over the opposite endomorphism ring, and for a retract X of T^m, Hom(T,X) is a retract of the free module of rank m via composition with the retraction data. -/
theorem OMA.solution : type_of% @OMA.S_mo_233845.main := by
  intro A T _ _ _
  exact ⟨part1 A T, fun m X _ _ i p h => part2 A T X m i p h⟩
