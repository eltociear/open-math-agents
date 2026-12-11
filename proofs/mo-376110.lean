import OMAStatements.S_mo_376110

open CategoryTheory HomotopicalAlgebra

universe u

namespace OMA.Sol_mo_376110

inductive Ob : Type u
  | a
  | b

def H (E F : Type u) : Ob.{u} → Ob.{u} → Type u
  | .a, .a => E
  | .a, .b => F
  | .b, .b => PUnit
  | .b, .a => PEmpty

def Two (_E _F : Type u) : Type u := Ob.{u}

def tid (E F : Type u) [Monoid E] : (x : Ob.{u}) → H E F x x
  | .a => (1 : E)
  | .b => PUnit.unit

def tcomp (E F : Type u) [Monoid E] [MulAction E F] :
    (x y z : Ob.{u}) → H E F x y → H E F y z → H E F x z
  | .a, .a, .a, f, g => ((show E from f) * (show E from g) : E)
  | .a, .a, .b, f, g => ((show E from f) • (show F from g) : F)
  | .a, .b, .b, f, _ => f
  | .b, .b, .b, _, _ => PUnit.unit
  | .b, .a, _, f, _ => PEmpty.elim f
  | .a, .b, .a, _, g => PEmpty.elim g

instance (E F : Type u) [Monoid E] [MulAction E F] : Category (Two E F) where
  Hom x y := H E F x y
  id x := tid E F x
  comp {x y z} f g := tcomp E F x y z f g
  id_comp {x y} f := by
    cases x <;> cases y
    · exact one_mul (M := E) f
    · exact one_smul E (α := F) f
    · exact PEmpty.elim f
    · rfl
  comp_id {x y} f := by
    cases x <;> cases y
    · exact mul_one (M := E) f
    · rfl
    · exact PEmpty.elim f
    · rfl
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first
      | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
      | exact mul_assoc (show E from f) (show E from g) (show E from h)
      | exact mul_smul (show E from f) (show E from g) (show F from h)
      | rfl

def mapF {E F E' F' : Type u} [Monoid E] [MulAction E F] [Monoid E'] [MulAction E' F']
    (φ : E →* E') (ψ : F → F') (hψ : ∀ (e : E) (f : F), ψ (e • f) = φ e • ψ f) :
    Two E F ⥤ Two E' F' where
  obj x := x
  map {x y} f := match x, y, f with
    | .a, .a, f => (φ (show E from f) : E')
    | .a, .b, f => (ψ (show F from f) : F')
    | .b, .b, _ => PUnit.unit
    | .b, .a, f => PEmpty.elim f
  map_id x := by
    cases x
    · exact φ.map_one
    · rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact PEmpty.elim f | exact PEmpty.elim g
      | exact φ.map_mul f g
      | exact hψ f g
      | rfl

abbrev M := ULift.{u} (ZMod 2)
abbrev CC := Two PUnit.{u + 1} PUnit.{u + 1}
abbrev XX := Two M.{u} M.{u}
abbrev YY := Two M.{u} PUnit.{u + 1}

def pX : XX.{u} ⥤ CC.{u} := mapF 1 (fun _ => PUnit.unit) (fun _ _ => rfl)
def pY : YY.{u} ⥤ CC.{u} := mapF 1 (fun _ => PUnit.unit) (fun _ _ => rfl)
def iF : YY.{u} ⥤ XX.{u} := mapF (MonoidHom.id _) (fun _ => (0 : M)) (fun e _ => (mul_zero e).symm)
def rF : XX.{u} ⥤ YY.{u} := mapF (MonoidHom.id _) (fun _ => PUnit.unit) (fun _ _ => rfl)

theorem hC {x y : CC.{u}} (f g : x ⟶ y) : f = g := by
  cases x <;> cases y
  · rfl
  · rfl
  · exact PEmpty.elim f
  · rfl

theorem liftX {x y : XX.{u}} {R S : CC.{u}} (f : R ⟶ S) (φ : x ⟶ y)
    (ha : pX.obj x = R) (hb : pX.obj y = S) : pX.IsHomLift f φ := by
  subst ha hb
  rw [hC f (pX.map φ)]
  infer_instance

theorem liftY {x y : YY.{u}} {R S : CC.{u}} (f : R ⟶ S) (φ : x ⟶ y)
    (ha : pY.obj x = R) (hb : pY.obj y = S) : pY.IsHomLift f φ := by
  subst ha hb
  rw [hC f (pY.map φ)]
  infer_instance

theorem fibX : pX.{u}.IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro t R f
  refine ⟨(show XX.{u} from R), ?_⟩
  cases R <;> cases t
  · refine ⟨𝟙 _, ?_⟩
    exact @Functor.IsStronglyCartesian.mk _ _ _ _ pX _ _ _ _ f (𝟙 _) (liftX _ _ rfl rfl)
      (fun {a'} g φ' _ => ⟨φ', ⟨liftX _ _ rfl rfl, Category.comp_id _⟩,
        fun χ ⟨_, hχ⟩ => by rw [← hχ]; exact (Category.comp_id _).symm⟩)
  · refine ⟨((1 : M) : H M M .a .b), ?_⟩
    refine @Functor.IsStronglyCartesian.mk _ _ _ _ pX _ _ _ _ f _ (liftX _ _ rfl rfl) ?_
    intro a' g φ' _
    cases a'
    · refine ⟨(φ' : M), ⟨liftX _ _ rfl rfl, mul_one (M := M) (φ' : M)⟩, ?_⟩
      rintro χ ⟨_, hχ⟩
      rw [← hχ]
      exact (mul_one (M := M) (χ : M)).symm
    · exact PEmpty.elim g
  · exact PEmpty.elim f
  · refine ⟨𝟙 _, ?_⟩
    exact @Functor.IsStronglyCartesian.mk _ _ _ _ pX _ _ _ _ f (𝟙 _) (liftX _ _ rfl rfl)
      (fun {a'} g φ' _ => ⟨φ', ⟨liftX _ _ rfl rfl, Category.comp_id _⟩,
        fun χ ⟨_, hχ⟩ => by rw [← hχ]; exact (Category.comp_id _).symm⟩)

theorem dom_of {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮] (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b : 𝒳}
    {f : R ⟶ S} {φ : a ⟶ b} (h : p.IsHomLift f φ) : p.obj a = R := by
  haveI := h
  exact CategoryTheory.IsHomLift.domain_eq p f φ

theorem ir_map : ∀ (x y : Ob.{u}) (f : H M.{u} PUnit.{u + 1} x y),
    (rF.map (iF.map (X := (show YY.{u} from x)) (Y := (show YY.{u} from y)) f) :
      H M PUnit x y) = f
  | .a, .a, _ => rfl
  | .a, .b, _ => rfl
  | .b, .b, _ => rfl
  | .b, .a, f => PEmpty.elim f

theorem ir : iF.{u} ⋙ rF.{u} = 𝟭 YY.{u} := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ir_map x y f

theorem notFibY : ¬ pY.{u}.IsFibered := by
  intro h
  obtain ⟨b0, φ, hφ⟩ := Functor.IsPreFibered.exists_isCartesian' (p := pY)
    (a := (Ob.b : YY.{u})) (R := (Ob.a : CC.{u})) PUnit.unit
  have hl := hφ.toIsHomLift
  have hd := dom_of pY hl
  cases b0
  · haveI := hl
    obtain ⟨χ, _, huniq⟩ := hφ.universal_property (φ' := φ)
    have h0 := huniq ((0 : M) : H M PUnit .a .a) ⟨liftY _ _ rfl rfl, rfl⟩
    have h1 := huniq ((1 : M) : H M PUnit .a .a) ⟨liftY _ _ rfl rfl, rfl⟩
    have h01 : (0 : M.{u}) = 1 := h0.trans h1.symm
    exact absurd (congrArg ULift.down h01) (by decide)
  · exact Ob.noConfusion hd

end OMA.Sol_mo_376110

open OMA.Sol_mo_376110 in
/-- Over the walking arrow, the fibration with a two-element monoid of labels on the arrow
retracts (by collapsing the labels) onto a category over it that has no cartesian lift; fibrant
objects are closed under retracts, fibered categories are not. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376110.main) := by
  intro h
  obtain ⟨Mo, hM⟩ := h (Cat.of CC)
  letI := Mo
  let Xo : Over (Cat.of CC) := Over.mk pX.toCatHom
  let Yo : Over (Cat.of CC) := Over.mk pY.toCatHom
  have hXf : IsFibrant Xo := (hM Xo).mp fibX
  let ρ : Retract Yo Xo :=
    { i := Over.homMk iF.toCatHom (by
        apply Cat.ext
        refine CategoryTheory.Functor.ext (fun _ => ?_) (fun x y f => ?_)
        · rfl
        exact hC _ _)
      r := Over.homMk rF.toCatHom (by
        apply Cat.ext
        refine CategoryTheory.Functor.ext (fun _ => ?_) (fun x y f => ?_)
        · rfl
        exact hC _ _)
      retract := by
        apply Over.OverMorphism.ext
        apply Cat.ext
        exact ir }
  let ρ' : RetractArrow (Limits.terminal.from Yo) (Limits.terminal.from Xo) :=
    { i := Arrow.homMk ρ.i (𝟙 _) (Limits.terminal.hom_ext _ _)
      r := Arrow.homMk ρ.r (𝟙 _) (Limits.terminal.hom_ext _ _)
      retract := by
        apply Arrow.hom_ext
        · simpa using ρ.retract
        · simp }
  have hYf : IsFibrant Yo :=
    ⟨MorphismProperty.of_retract ρ' (Fibration.mem (f := Limits.terminal.from Xo))⟩
  exact notFibY ((hM Yo).mpr hYf)
