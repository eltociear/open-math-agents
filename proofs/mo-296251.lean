import OMAStatements.S_mo_296251
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

namespace OMA.P_mo_296251

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C)

lemma kerι {X Y : C} (n : ℤ) [t.IsLE Y n] (f : Y ⟶ (t.truncLT n).obj X)
    (hf : f ≫ (t.truncLTι n).app X = 0) : f = 0 := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _
    (t.triangleLTGE_distinguished n X)) f hf
  have hg' := t.zero_of_isLE_of_isGE g n (n + 1) (by lia) inferInstance
    (t.isGE_shift _ n (-1) (n + 1) (by lia))
  rw [hg, hg']
  exact Limits.zero_comp

lemma injι {X Y : C} (n : ℤ) [t.IsLE Y n] :
    Function.Injective (fun g : Y ⟶ (t.truncLT n).obj X => g ≫ (t.truncLTι n).app X) := by
  intro a b h
  rw [← sub_eq_zero]
  apply kerι t n
  simp only at h
  rw [Preadditive.sub_comp, h, sub_self]

lemma liftι {X Y : C} (n : ℤ) (f : Y ⟶ X) (hf : f ≫ (t.truncGEπ n).app X = 0) :
    ∃ g : Y ⟶ (t.truncLT n).obj X, g ≫ (t.truncLTι n).app X = f := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (t.triangleLTGE_distinguished n X) f hf
  exact ⟨g, hg.symm⟩

lemma liftπ {X Y : C} (n : ℤ) (h : Y ⟶ (t.truncGE n).obj X)
    (hh : h ≫ (t.truncGEδLT n).app X = 0) :
    ∃ f : Y ⟶ X, f ≫ (t.truncGEπ n).app X = h := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (t.triangleLTGE_distinguished n X) h hh
  exact ⟨g, hg.symm⟩

end OMA.P_mo_296251

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
  OMA.P_mo_296251 in
/-- Long exact Hom(U,-) sequences of the truncation triangles; converse via X = Y, τ≥-1 τ<0 Y = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_296251.main := by
  intro C _ _ _ _ _ _ t U _ _
  constructor
  · intro hyp X
    dsimp only
    have : t.IsLE U 1 := t.isLE_of_le U 0 1 (by lia)
    refine ⟨⟨injι t 1, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
    · intro f
      have : t.IsLE U 1 := t.isLE_of_le U 0 1 (by lia)
      exact liftι t 1 f (t.zero _ 0 1)
    · intro h
      have := t.isLE_truncLT_obj X 0 (-1)
      have : t.IsLE (((t.truncLT 0).obj X)⟦(1 : ℤ)⟧) (-2) :=
        t.isLE_shift _ (-1) 1 (-2) (by lia)
      exact liftπ t 0 h (hyp _ this _)
    · intro f
      constructor
      · intro hf
        obtain ⟨g, hg⟩ := liftι t 0 f hf
        exact ⟨g, hg, fun g' hg' => injι t 0 (by simp only; rw [hg, hg'])⟩
      · rintro ⟨g, hg, -⟩
        rw [← hg]
        simp
    · intro a b h
      simp only at h
      rw [← sub_eq_zero]
      have h0 : (a - b) ≫ (t.truncGEπ (-1)).app ((t.truncLT 0).obj X) = 0 := by
        rw [Preadditive.sub_comp, h, sub_self]
      obtain ⟨k, hk⟩ := liftι t (-1) _ h0
      have : t.IsLE ((t.truncLT (-1)).obj ((t.truncLT 0).obj X)) (-2) :=
        t.isLE_truncLT_obj _ _ _ (by lia)
      rw [← hk, hyp _ this k, zero_comp]
    · intro h
      have := t.isLE_truncLT_obj ((t.truncLT 0).obj X) (-1) (-2)
      have : t.IsLE (((t.truncLT (-1)).obj ((t.truncLT 0).obj X))⟦(1 : ℤ)⟧) (-3) :=
        t.isLE_shift _ (-2) 1 (-3) (by lia)
      have : t.IsLE (((t.truncLT (-1)).obj ((t.truncLT 0).obj X))⟦(1 : ℤ)⟧) (-2) :=
        t.isLE_of_le _ (-3) (-2) (by lia)
      exact liftπ t (-1) h (hyp _ this _)
  · intro hyp Y hY f
    have h4 := (hyp Y).2.2.2.1
    have hY1 : t.IsLE Y (-1) := t.isLE_of_le Y (-2) (-1) (by lia)
    have hι : IsIso ((t.truncLTι 0).app Y) := (t.isLE_iff_isIso_truncLTι_app (-1) 0 (by lia) Y).1 hY1
    have hL : t.IsLE ((t.truncLT 0).obj Y) (-2) := inferInstance
    have hZ : IsZero ((t.truncGE (-1)).obj ((t.truncLT 0).obj Y)) :=
      t.isZero_truncGE_obj_of_isLE (-2) (-1) (by lia) _
    have hg : f ≫ inv ((t.truncLTι 0).app Y) = 0 := h4 (hZ.eq_of_tgt _ _)
    calc f = (f ≫ inv ((t.truncLTι 0).app Y)) ≫ (t.truncLTι 0).app Y := by simp
      _ = 0 := by rw [hg, zero_comp]
