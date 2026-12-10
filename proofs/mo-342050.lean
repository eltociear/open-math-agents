import OMAStatements.S_mo_342050
import Mathlib

namespace OMA.Sol342050

open OMA.S_mo_342050

theorem str_ext {C : SmallCat} {M : MonadOn C} {A : EMAlg M} (s t : CoEMStr M A)
    (e : s.coalg = t.coalg) : s = t := by
  cases s
  cases t
  cases e
  rfl

theorem hom_ext {C : SmallCat} {M : MonadOn C} {A B : CoEMObj M} (h k : CoEMHom A B)
    (e : h.hom = k.hom) : h = k := by
  cases h
  cases k
  cases e
  rfl

def canonStr {C : SmallCat} (M : MonadOn C) (X : C.Obj) : CoEMStr M (freeAlg M X) where
  coalg := M.map (M.eta X)
  alg_comm := (M.mu_nat (M.eta X)).symm
  counit := M.mu_map_eta X
  coassoc := by
    show C.comp (M.map (M.eta X)) (M.map (M.map (M.eta X))) =
      C.comp (M.map (M.eta X)) (M.map (M.eta (M.T X)))
    rw [← M.map_comp, ← M.map_comp, M.eta_nat (M.eta X)]

def canonLift {C : SmallCat} (M : MonadOn C) : ComparisonLift M where
  str := canonStr M
  map := fun {X Y} f =>
    { hom := M.map f
      alg_comm := (M.mu_nat f).symm
      coalg_comm := by
        show C.comp (M.map (M.eta X)) (M.map (M.map f)) = C.comp (M.map f) (M.map (M.eta Y))
        rw [← M.map_comp, ← M.map_comp, M.eta_nat f] }
  map_id := fun X => M.map_id X
  map_comp := fun f g => M.map_comp f g
  forget_map := fun _ => rfl
  unit_compat := fun _ => rfl

theorem lift_ext {C : SmallCat} {M : MonadOn C} (L L' : ComparisonLift M) : L = L' := by
  rcases L with ⟨s, m, a, b, c, d⟩
  rcases L' with ⟨s', m', a', b', c', d'⟩
  have hs : s = s' := funext fun X => str_ext _ _ (by rw [d X, d' X, c, c'])
  subst hs
  have hm : @m = @m' := by
    funext X Y f
    exact hom_ext _ _ (by rw [c, c'])
  subst hm
  rfl

def objEquiv (C : SmallCat) : C.Obj ≃ CoEMObj (idMonad C) where
  toFun := fun X =>
    { toAlg := { carrier := X, alg := C.id X, unit := C.id_comp _, assoc := rfl }
      str := { coalg := C.id X, alg_comm := rfl, counit := C.id_comp _, coassoc := rfl } }
  invFun := fun A => A.toAlg.carrier
  left_inv := fun _ => rfl
  right_inv := by
    intro A
    rcases A with ⟨⟨X, alg, hu, ha⟩, ⟨co, h1, h2, h3⟩⟩
    have e1 : alg = C.id X := (C.id_comp alg).symm.trans hu
    subst e1
    have e2 : co = C.id X := (C.comp_id co).symm.trans h2
    subst e2
    rfl

abbrev ZHom (X Y : Bool) : Type := {b : Bool // (X = true ∨ Y = true) → b = false}

theorem zhom_true {X : Bool} (f g : ZHom X true) : f = g :=
  Subtype.ext ((f.2 (Or.inr rfl)).trans (g.2 (Or.inr rfl)).symm)

def ZC : SmallCat where
  Obj := Bool
  Hom := ZHom
  id := fun X => ⟨!X, by rintro (h | h) <;> simp [h]⟩
  comp := fun f g => ⟨f.1 && g.1, by
    rintro (h | h)
    · rw [f.2 (Or.inl h), Bool.false_and]
    · rw [g.2 (Or.inr h), Bool.and_false]⟩
  id_comp := by
    intro X Y f
    apply Subtype.ext
    rcases X with _ | _
    · exact Bool.true_and _
    · show (false && f.1) = f.1
      rw [f.2 (Or.inl rfl)]
      rfl
  comp_id := by
    intro X Y f
    apply Subtype.ext
    rcases Y with _ | _
    · exact Bool.and_true _
    · show (f.1 && false) = f.1
      rw [f.2 (Or.inr rfl)]
      rfl
  assoc := fun f g h => Subtype.ext (Bool.and_assoc _ _ _)

def ZM : MonadOn ZC where
  T := fun _ => true
  map := fun _ => ⟨false, fun _ => rfl⟩
  map_id := fun _ => zhom_true _ _
  map_comp := fun _ _ => zhom_true _ _
  eta := fun _ => ⟨false, fun _ => rfl⟩
  eta_nat := fun _ => zhom_true _ _
  mu := fun _ => ⟨false, fun _ => rfl⟩
  mu_nat := fun _ => zhom_true _ _
  mu_eta := fun _ => zhom_true _ _
  mu_map_eta := fun _ => zhom_true _ _
  mu_assoc := fun _ => zhom_true _ _

theorem not_faithful (L : ComparisonLift ZM) : ¬ L.IsFaithful := by
  intro hf
  have h1 : (⟨true, fun h => absurd h (by decide)⟩ : ZHom false false) =
      ⟨false, fun _ => rfl⟩ :=
    @hf false false _ _ (hom_ext _ _ (zhom_true _ _))
  have h2 := congrArg Subtype.val h1
  exact Bool.noConfusion h2

theorem sol : type_of% @OMA.S_mo_342050.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C M
    exact ⟨canonLift M, trivial, fun L _ => lift_ext _ _⟩
  · intro C M L
    constructor
    · intro hf X Y f g h
      exact hf f g (hom_ext _ _ (by rw [L.forget_map, L.forget_map, h]))
    · intro hi X Y f g h
      have h2 := congrArg CoEMHom.hom h
      rw [L.forget_map, L.forget_map] at h2
      exact hi f g h2
  · intro C L
    refine ⟨⟨objEquiv C⟩, fun X Y => ⟨?_⟩⟩
    exact
      { toFun := fun f => L.map f
        invFun := fun h => h.hom
        left_inv := fun f => L.forget_map f
        right_inv := fun h => hom_ext _ _ (L.forget_map h.hom) }
  · exact ⟨ZC, ZM, not_faithful⟩

end OMA.Sol342050

theorem OMA.solution : type_of% @OMA.S_mo_342050.main := OMA.Sol342050.sol
