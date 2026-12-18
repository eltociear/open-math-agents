import OMAStatements.S_mo_353214
import Mathlib
open CategoryTheory Limits in
/-- The homotopy H makes X contractible after inverting the projection X ⨯ I → X, so Q X ≅ Q ⊤;
and Q ⊤ has only the identity endomorphism, by lifting the natural transformation Q ⟶ const (Q ⊤). -/
theorem OMA.solution : type_of% @OMA.S_mo_353214.main := by
  intro C _ _ W X I _ z o a H h₀ h₁ hw Y e
  have hiso : IsIso (W.Q.map (prod.fst : X ⨯ I ⟶ X)) := Localization.inverts W.Q W _ hw
  have hs : W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ z)) =
      W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ o)) := by
    rw [← cancel_mono (W.Q.map (prod.fst : X ⨯ I ⟶ X)), ← Functor.map_comp, ← Functor.map_comp,
      prod.lift_fst, prod.lift_fst]
  have hid : 𝟙 (W.Q.obj X) = W.Q.map (terminal.from X) ≫ W.Q.map a := by
    rw [← Functor.map_comp, ← h₁, Functor.map_comp, ← hs, ← Functor.map_comp, h₀, CategoryTheory.Functor.map_id]
  let e' : W.Q.obj X ≅ W.Q.obj (⊤_ C) :=
    { hom := W.Q.map (terminal.from X)
      inv := W.Q.map a
      hom_inv_id := hid.symm
      inv_hom_id := by
        rw [← Functor.map_comp, Subsingleton.elim (a ≫ terminal.from X) (𝟙 _), CategoryTheory.Functor.map_id] }
  -- the endomorphisms of Q ⊤ are trivial
  let F₂ : C ⥤ W.Localization := (Functor.const C).obj (W.Q.obj (⊤_ C))
  let F₂' : W.Localization ⥤ W.Localization := (Functor.const _).obj (W.Q.obj (⊤_ C))
  let _ : Localization.Lifting W.Q W F₂ F₂' := ⟨NatIso.ofComponents (fun _ => Iso.refl _) (by simp [F₂, F₂'])⟩
  let τ : W.Q ⟶ F₂ :=
    { app := fun Z => W.Q.map (terminal.from Z)
      naturality := by
        intro Z Z' f
        simp only [F₂, Functor.const_obj_map, ← Functor.map_comp]
        congr 1
        exact Subsingleton.elim _ _ }
  let η := Localization.liftNatTrans W.Q W W.Q F₂ (𝟭 _) F₂' τ
  have hη : η.app (W.Q.obj (⊤_ C)) = 𝟙 _ := by
    simp only [η, Localization.liftNatTrans_app]
    simp [τ, Subsingleton.elim (terminal.from (⊤_ C)) (𝟙 _)]
    rfl
  have hend : ∀ g : W.Q.obj (⊤_ C) ⟶ W.Q.obj (⊤_ C), g = 𝟙 _ := by
    intro g
    have := η.naturality g
    simpa [F₂', hη] using this
  let φ : Y ≅ W.Q.obj (⊤_ C) := e ≪≫ e'
  exact ⟨{ default := φ.inv
           uniq := fun g => by
             rw [← cancel_mono φ.hom, φ.inv_hom_id]
             exact hend _ }⟩
