import OMAStatements.S_mo_371697
import Mathlib

namespace OMA.P_mo_371697
open CategoryTheory DualNumber OMA.S_mo_371697

theorem compare_surj {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) : Function.Surjective (compare f) := by
  rintro ⟨⟨a, z⟩, h⟩
  obtain ⟨a', ha'⟩ := hf z.snd
  refine ⟨((a, a') : A × A), ?_⟩
  apply Subtype.ext
  have h' : f a = z.fst := h
  change ((a, ((f a, f a') : B × B)) : A × (B × B)) = (a, z)
  rw [h', ha']
  rfl

theorem compare_sq {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x y : A[ε]) (hx : compare f x = 0) (hy : compare f y = 0) : x * y = 0 := by
  have hx1 : x.fst = 0 := congrArg (fun p => p.val.1) hx
  have hy1 : y.fst = 0 := congrArg (fun p => p.val.1) hy
  apply TrivSqZeroExt.ext
  · simp [hx1]
  · simp [hx1, hy1]

end OMA.P_mo_371697

open CategoryTheory DualNumber OMA.S_mo_371697 in
/-- compare is surjective with square-zero kernel, so unobstructedness lifts the glued object over A ×_B B[ε] to A[ε]; naturality of c transports the class, giving surjectivity of restriction. -/
theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  refine ⟨OMA.P_mo_371697.compare_surj f hf, ?_⟩
  intro F hunob U V r s q c hglue x HA HB restrict classA classB hsurj hinv hres hB
  obtain ⟨z, i, rfl⟩ := hsurj hB
  obtain ⟨p, a, b, hab⟩ := hglue x z i
  obtain ⟨d, ⟨e⟩⟩ := hunob (joint f) (compare f) (OMA.P_mo_371697.compare_surj f hf)
    (OMA.P_mo_371697.compare_sq f) p
  refine ⟨classA d (U.mapIso e ≪≫ a), ?_⟩
  rw [hres d (U.mapIso e ≪≫ a)]
  apply hinv _ _ _ _ (V.mapIso e ≪≫ b)
  apply Iso.ext
  have h1 := congrArg Iso.hom hab
  have h2 := c.hom.naturality e.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.app_hom, Functor.comp_map] at h1 h2 ⊢
  rw [h1, ← Category.assoc, h2, Category.assoc]
