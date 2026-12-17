import OMAStatements.S_mo_289903
import Mathlib

namespace OMA.P_mo_289903

open CategoryTheory Limits HomotopicalAlgebra Opposite OMA.S_mo_289903

def thinModel (α : Type) [Category.{0} α] [Cf : CategoryWithCofibrations α]
    [Fb : CategoryWithFibrations α] [Wk : CategoryWithWeakEquivalences α]
    [HasFiniteLimits α] [HasFiniteColimits α]
    (hC : cofibrations α = MorphismProperty.isomorphisms α)
    (hF : fibrations α = ⊤) (hW : weakEquivalences α = ⊤) : ModelCategory α where
  categoryWithFibrations := Fb
  categoryWithCofibrations := Cf
  categoryWithWeakEquivalences := Wk
  cm2 := by rw [hW]; infer_instance
  cm3a := by rw [hW]; exact ⟨fun _ _ => trivial⟩
  cm3b := by rw [hF]; exact ⟨fun _ _ => trivial⟩
  cm3c := by rw [hC]; infer_instance
  cm4a := fun i p hi _ _ => by
    have h := hi.mem
    rw [hC] at h
    haveI : IsIso i := h
    infer_instance
  cm4b := fun i p hi _ _ => by
    have h := hi.mem
    rw [hC] at h
    haveI : IsIso i := h
    infer_instance
  cm5a := ⟨fun f => ⟨{
      Z := _
      i := 𝟙 _
      p := f
      fac := Category.id_comp f
      hi := ⟨(by rw [hC]; exact IsIso.id _), (by rw [hW]; trivial)⟩
      hp := (by rw [hF]; trivial) }⟩⟩
  cm5b := ⟨fun f => ⟨{
      Z := _
      i := 𝟙 _
      p := f
      fac := Category.id_comp f
      hi := (by rw [hC]; exact IsIso.id _)
      hp := ⟨(by rw [hF]; trivial), (by rw [hW]; trivial)⟩ }⟩⟩

def idOp : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute n k hn hk := by
    subst hn
    simp [hk 0]

theorem idOp_isId : IsIdentityOperad idOp := fun _ => Iff.rfl

instance algLimits : HasFiniteLimits (Algebra idOp) :=
  ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence
    (algebraEquivalence idOp_isId).functor⟩

instance algColimits : HasFiniteColimits (Algebra idOp) :=
  ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence
    (algebraEquivalence idOp_isId).functor⟩

theorem algCof_eq :
    @cofibrations (Algebra idOp) _ (algebraCof idOp_isId) =
      MorphismProperty.isomorphisms (Algebra idOp) := by
  ext X Y f
  constructor
  · intro hf
    haveI : IsIso ((algebraEquivalence idOp_isId).functor.map f) := hf
    exact isIso_of_reflects_iso f (algebraEquivalence idOp_isId).functor
  · intro hf
    haveI : IsIso f := hf
    exact (inferInstance : IsIso ((algebraEquivalence idOp_isId).functor.map f))

theorem not_reedy : ¬ ReedyCofibrant idOp_isId (bar idOp_isId True) := by
  intro hR
  have h0 := hR 0
  letI := algebraColimits idOp_isId
  have hiso : IsIso ((algebraEquivalence idOp_isId).functor.map
      (latchingMap (bar idOp_isId True) 0)) := h0
  have empty : ∀ j : LatchingIndex 0, False := fun j => by
    have := j.prop.2
    exact Nat.not_lt_zero _ this
  let c : Cocone (latchingForget 0 ⋙ bar idOp_isId True) :=
    { pt := ⟨False, fun n hn xs => (xs ⟨0, by have : n = 1 := hn; omega⟩).elim⟩
      ι := { app := fun j => (empty j).elim
             naturality := fun j _ _ => (empty j).elim } }
  have hTrue : ((algebraEquivalence idOp_isId).functor.obj
      ((bar idOp_isId True).obj (op (SimplexCategory.mk 0)))) := trivial
  have hc := (inv ((algebraEquivalence idOp_isId).functor.map
      (latchingMap (bar idOp_isId True) 0))).le hTrue
  exact (colimit.desc _ c).le hc

end OMA.P_mo_289903

open OMA.P_mo_289903

/-- Prop with isomorphisms as cofibrations and all maps as fibrations and weak equivalences
is a model category (isos lift against everything, factor f = 𝟙 ≫ f), the same holds for
algebras over the identity operad, and the degree-0 latching map False → True of the
constant bar construction is not an isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_289903.main := by
  refine ⟨@thinModel Prop _ OMA.S_mo_289903.cof OMA.S_mo_289903.fib OMA.S_mo_289903.weq _ _
      rfl rfl rfl, idOp, idOp_isId,
    @thinModel (OMA.S_mo_289903.Algebra idOp) _ (OMA.S_mo_289903.algebraCof idOp_isId)
      (OMA.S_mo_289903.algebraFib idOp_isId) (OMA.S_mo_289903.algebraWeq idOp_isId) _ _
      algCof_eq rfl rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, not_reedy⟩
