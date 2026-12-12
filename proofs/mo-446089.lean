import OMAStatements.S_mo_446089
import Mathlib

/-- Shear identities are coordinatewise ring identities; a nonzero shear class exists for `g > 1`
(take `γ ≡ 1`); twisting a crossed homomorphism by a coboundary stays crossed and is coinvariant-
equivalent (each `act g` is additive); a principal crossed hom vanishes at an element acting
trivially; and `w = (1 - g) γ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_446089.main := by
  open OMA.S_mo_446089 in
  refine ⟨fun g γ => ⟨fun x y => ?_, fun x => ?_, fun x => ?_, ?_⟩, fun g hg => ?_,
    fun M k v hk => ⟨fun a b => ?_, fun h => ⟨v, by abel⟩⟩, fun M k h htriv hkh hp => ?_,
    fun g γ => ⟨fun i => (1 - (g : ℤ)) * γ i, fun i => by ring⟩⟩
  all_goals try (refine Prod.ext ?_ (funext fun i => ?_) <;>
    simp [pushShear, bundleAdd, trivVerticalEuler] <;> ring)
  · refine ⟨fun _ => 1, fun h => ?_⟩
    have := congrArg (fun x => x.2 ⟨0, by omega⟩) h
    simp only [pushShear, trivVerticalEuler] at this
    omega
  · have hsub : ∀ x y, M.act a (x - y) = M.act a x - M.act a y := fun x y =>
      (AddMonoidHom.mk' (M.act a) (M.act_add a)).map_sub x y
    show k (a * b) + (M.act (a * b) v - v) = (k a + (M.act a v - v)) + M.act a (k b + (M.act b v - v))
    have hadd := M.act_add a (k b) (M.act b v - v)
    rw [hk, M.act_mul, hadd, hsub]
    abel
  · obtain ⟨v, hv⟩ := hp
    exact hkh (by rw [hv, htriv, sub_self])
