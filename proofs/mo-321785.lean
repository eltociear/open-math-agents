import OMAStatements.S_mo_321785
import Mathlib

open CategoryTheory Limits in
/-- The forgetful functor of modules preserves all limits (Mathlib instance); for multiplication by 2 on ℤ the cokernel ℤ/2 identifies 1 and 3, but the map sending even numbers to 0 and odd n to n coequalises the underlying functions and separates them. -/
theorem OMA.solution : type_of% @OMA.S_mo_321785.main := by
  constructor
  · intro R _
    exact ⟨inferInstance, fun M N f => inferInstance⟩
  · let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    let f : M ⟶ M := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
    refine ⟨M, f, fun hP => ?_⟩
    have L := isColimitCoforkMapOfIsColimit (forget (ModuleCat.{0} ℤ)) (coequalizer.condition f 0)
      (coequalizerIsCoequalizer f 0)
    have w := coequalizer.condition f 0
    have hπ : ∀ x : ℤ, (coequalizer.π f 0).hom (2 * x) = 0 := by
      intro x
      have h : (f ≫ coequalizer.π f 0).hom x =
          ((0 : M ⟶ M) ≫ coequalizer.π f 0).hom x := by rw [w]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, map_zero] at h
      have e : f.hom x = 2 * x := by simp [f]
      rw [e] at h
      exact h
    have h13 : (coequalizer.π f 0).hom (3 : ℤ) = (coequalizer.π f 0).hom (1 : ℤ) := by
      have e : (3 : ℤ) = 1 + 2 * 1 := by norm_num
      rw [e, map_add, hπ, add_zero]
    let k : (forget (ModuleCat.{0} ℤ)).obj M ⟶ (ℤ : Type) :=
      TypeCat.ofHom (fun n : ℤ => if Even n then 0 else n)
    have hk : (forget (ModuleCat.{0} ℤ)).map f ≫ k = (forget (ModuleCat.{0} ℤ)).map 0 ≫ k := by
      ext x
      simp [k, f]
    obtain ⟨l, hl⟩ := Cofork.IsColimit.desc' L k hk
    have h1 := ConcreteCategory.congr_hom hl (1 : ℤ)
    have h3 := ConcreteCategory.congr_hom hl (3 : ℤ)
    simp [k] at h1 h3
    have h13' : (ConcreteCategory.hom (cokernel.π f)) (3 : ℤ) =
        (ConcreteCategory.hom (cokernel.π f)) (1 : ℤ) := h13
    rw [h13', h1, if_neg (by decide)] at h3
    norm_num at h3
