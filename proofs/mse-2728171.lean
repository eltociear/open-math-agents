import OMAStatements.S_mse_2728171
import Mathlib

namespace OMA.P_mse_2728171

open OMA.S_mse_2728171

theorem inv_id (G : SmallGroupoid) (x : G.Obj) : G.inv (G.id x) = G.id x := by
  have := G.comp_inv (G.id x)
  rwa [G.id_comp] at this

theorem act_inv_act (G : SmallGroupoid) (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y) (s) :
    F.act (G.inv g) (F.act g s) = s := by
  rw [← F.act_comp, G.inv_comp, F.act_id]

theorem act_act_inv (G : SmallGroupoid) (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y) (t) :
    F.act g (F.act (G.inv g) t) = t := by
  rw [← F.act_comp, G.comp_inv, F.act_id]

theorem aux (G : SmallGroupoid) (x₀ : G.Obj) (F : GpdAction G) {x y : G.Obj} (h : G.Hom x y)
    (γx : G.Hom x₀ x) (γy : G.Hom x₀ y) (w : F.stalk x₀) :
    F.act γy (F.act (G.comp (G.inv γy) (G.comp h γx)) w) = F.act h (F.act γx w) := by
  rw [← F.act_comp, ← F.act_comp, G.comp_assoc, G.comp_inv, G.id_comp]

theorem homExt {G : SmallGroupoid} {F₁ F₂ : GpdAction G} (f g : GpdActionHom F₁ F₂)
    (h : ∀ x s, f.app x s = g.app x s) : f = g := by
  obtain ⟨fa, fe⟩ := f
  obtain ⟨ga, ge⟩ := g
  have : fa = ga := funext fun x => funext fun s => h x s
  subst this
  rfl

theorem part2 (G : SmallGroupoid) (x₀ : G.Obj) (γ : ∀ x, G.Hom x₀ x) (hγ : γ x₀ = G.id x₀) :
      (∀ S : GpdAction (VertexGroup G x₀),
        ∃ (φ : GpdActionHom (resAction G x₀ (indAction G x₀ γ S)) S)
          (ψ : GpdActionHom S (resAction G x₀ (indAction G x₀ γ S))),
          (∀ u s, ψ.app u (φ.app u s) = s) ∧ (∀ u s, φ.app u (ψ.app u s) = s)) ∧
      (∀ F : GpdAction G,
        ∃ (η : GpdActionHom (indAction G x₀ γ (resAction G x₀ F)) F)
          (ε : GpdActionHom F (indAction G x₀ γ (resAction G x₀ F))),
          (∀ x s, ε.app x (η.app x s) = s) ∧ (∀ x s, η.app x (ε.app x s) = s)) ∧
      (∀ F₁ F₂ : GpdAction G,
        ∃ (toV : GpdActionHom F₁ F₂ → GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂))
          (fromV : GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂) → GpdActionHom F₁ F₂),
          (∀ f, fromV (toV f) = f) ∧ (∀ g, toV (fromV g) = g)) := by
  have key : ∀ g : G.Hom x₀ x₀, G.comp (G.inv (γ x₀)) (G.comp g (γ x₀)) = g := by
    intro g; rw [hγ, inv_id, G.comp_id, G.id_comp]
  refine ⟨?_, ?_, ?_⟩
  · intro S
    refine ⟨⟨fun _ s => s, fun g s => congrArg (fun h => S.act h s) (key g)⟩,
      ⟨fun _ s => s, fun g s => (congrArg (fun h => S.act h s) (key g)).symm⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
  · intro F
    refine ⟨⟨fun x s => F.act (γ x) s, ?_⟩, ⟨fun x t => F.act (G.inv (γ x)) t, ?_⟩, ?_, ?_⟩
    · intro x y g
      change ∀ s : F.stalk x₀,
        F.act (γ y) (F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) s) = F.act g (F.act (γ x) s)
      intro s
      rw [← F.act_comp, ← F.act_comp, G.comp_assoc, G.comp_inv, G.id_comp]
    · intro x y g t
      show F.act (G.inv (γ y)) (F.act g t) =
        F.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) (F.act (G.inv (γ x)) t)
      rw [← F.act_comp, ← F.act_comp, ← G.comp_assoc, ← G.comp_assoc, G.comp_inv, G.comp_id]
    · intro x s; exact act_inv_act G F (γ x) s
    · intro x s; exact act_act_inv G F (γ x) s
  · intro F₁ F₂
    refine ⟨fun f => ⟨fun _ s => f.app x₀ s, fun g s => f.equivar g s⟩,
      fun g => ⟨fun x s => F₂.act (γ x) (g.app () (F₁.act (G.inv (γ x)) s)), ?_⟩, ?_, ?_⟩
    · intro x y h s
      have e : F₁.act (G.inv (γ y)) (F₁.act h s) =
          F₁.act (G.comp (G.inv (γ y)) (G.comp h (γ x))) (F₁.act (G.inv (γ x)) s) := by
        rw [← F₁.act_comp, ← F₁.act_comp, ← G.comp_assoc, ← G.comp_assoc, G.comp_inv, G.comp_id]
      have ge : g.app () (F₁.act (G.comp (G.inv (γ y)) (G.comp h (γ x))) (F₁.act (G.inv (γ x)) s))
          = F₂.act (G.comp (G.inv (γ y)) (G.comp h (γ x))) (g.app () (F₁.act (G.inv (γ x)) s)) :=
        g.equivar (x := ()) (y := ()) (G.comp (G.inv (γ y)) (G.comp h (γ x)))
          (F₁.act (G.inv (γ x)) s)
      change F₂.act (γ y) (g.app () (F₁.act (G.inv (γ y)) (F₁.act h s))) =
        F₂.act h (F₂.act (γ x) (g.app () (F₁.act (G.inv (γ x)) s)))
      rw [e, ge]
      exact aux G x₀ F₂ h (γ x) (γ y) _
    · intro f
      apply homExt
      intro x s
      change F₂.act (γ x) (f.app x₀ (F₁.act (G.inv (γ x)) s)) = f.app x s
      rw [f.equivar, act_act_inv]
    · intro g
      apply homExt
      intro u
      change ∀ s : F₁.stalk x₀, F₂.act (γ x₀) (g.app () (F₁.act (G.inv (γ x₀)) s)) = g.app () s
      intro s
      rw [hγ, inv_id, F₁.act_id]
      exact F₂.act_id x₀ _

def G2 : SmallGroupoid where
  Obj := Bool
  Hom := fun _ _ => ZMod 2
  id := fun _ => 0
  comp := fun h g => h + g
  inv := fun g => -g
  id_comp := fun g => zero_add g
  comp_id := fun g => add_zero g
  comp_assoc := fun h g f => (add_assoc h g f).symm
  inv_comp := fun g => neg_add_cancel g
  comp_inv := fun g => add_neg_cancel g

def FC : GpdAction G2 where
  stalk := fun _ => ZMod 2
  act := fun {_ _} (g : ZMod 2) (s : ZMod 2) => g + s
  act_id := fun _ (s : ZMod 2) => zero_add s
  act_comp := fun {_ _ _} (h g : ZMod 2) (s : ZMod 2) => add_assoc h g s

def FT : GpdAction G2 where
  stalk := fun _ => Bool
  act := fun _ s => s
  act_id := fun _ _ => rfl
  act_comp := fun _ _ _ => rfl

end OMA.P_mse_2728171

/-- Groupoid action algebra: Res/Ind are inverse via the spanning tree, orbit-stabilizer is direct, and a 2-object Z/2 groupoid separates free and trivial actions. -/
theorem OMA.solution : type_of% @OMA.S_mse_2728171.main := by
  open OMA.S_mse_2728171 OMA.P_mse_2728171 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G F x y g
    exact ⟨fun s => act_inv_act G F g s, fun t => act_act_inv G F g t⟩
  · intro G x₀ γ hγ
    exact part2 G x₀ γ hγ
  · intro G x₀ S s₀
    have hc : ∀ (h g : G.Hom x₀ x₀) s, S.act (y := ()) (G.comp h g) s =
        S.act (y := ()) h (S.act (y := ()) g s) := fun h g s => S.act_comp (x := ()) h g s
    have hi : ∀ s, S.act (y := ()) (G.id x₀) s = s := fun s => S.act_id () s
    refine ⟨hi s₀, ?_, ?_, ?_⟩
    · intro g₁ g₂ h1 h2; rw [hc, h2, h1]
    · intro g hg
      have := hc (G.inv g) g s₀
      rw [G.inv_comp, hi, hg] at this
      exact this.symm
    · intro g₁ g₂
      constructor
      · intro h
        rw [hc, h, ← hc, G.inv_comp, hi]
      · intro h
        have := congrArg (S.act (y := ()) g₂) h
        rw [← hc, G.comp_assoc, G.comp_inv, G.id_comp] at this
        exact this
  · refine ⟨G2, false, true, FC, FT, Bool.false_ne_true, ?_, ?_, ?_, ?_⟩
    · intro (a : ZMod 2) (b : ZMod 2)
      exact ⟨(b - a : ZMod 2), sub_add_cancel b a⟩
    · rintro (g : ZMod 2) ⟨(a : ZMod 2), ha⟩
      have h' : g + a = a := ha
      exact (by simpa using h' : g = 0)
    · exact ⟨true, false, (show (true : Bool) ≠ false by decide), fun _ => rfl⟩
    · rintro ⟨φ, ψ, h⟩
      have e : φ.app false ((1 : ZMod 2) + (0 : ZMod 2)) = φ.app false (0 : ZMod 2) :=
        φ.equivar (x := false) (y := false) (1 : ZMod 2) (0 : ZMod 2)
      have h1 : ψ.app false (φ.app false ((1 : ZMod 2) + (0 : ZMod 2))) = (1 : ZMod 2) + 0 :=
        h false ((1 : ZMod 2) + (0 : ZMod 2))
      have h0 : ψ.app false (φ.app false (0 : ZMod 2)) = (0 : ZMod 2) := h false (0 : ZMod 2)
      rw [e, h0] at h1
      exact absurd h1 (show ¬ ((0 : ZMod 2) = 1 + 0) by decide)
