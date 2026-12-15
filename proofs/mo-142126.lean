import OMAStatements.S_mo_142126

namespace OMA.P_mo_142126
open OMA.S_mo_142126

theorem cm_ext {X Y : TopSpace} {f g : ContMap X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f, _⟩ := f; obtain ⟨g, _⟩ := g
  have : f = g := funext h
  subst this; rfl

theorem fh_ext {L₁ L₂ : Frame} {f g : FrameHom L₁ L₂} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  obtain ⟨f, _, _, _⟩ := f; obtain ⟨g, _, _, _⟩ := g
  have : f = g := funext h
  subst this; rfl

theorem of_ext {X : TopSpace} {U V : (openFrame X).Carrier} (h : ∀ x, U.1 x ↔ V.1 x) : U = V :=
  Subtype.ext (funext fun x => propext (h x))

theorem co_ext {Y : CosimplicialTop} {X : SSet} {U V : CompatOpen Y X}
    (h : ∀ n x y, (U.openAt n x).1 y ↔ (V.openAt n x).1 y) : U = V := by
  obtain ⟨u, _⟩ := U; obtain ⟨v, _⟩ := V
  have : u = v := funext fun n => funext fun x => of_ext (h n x)
  subst this; rfl

theorem ss_ext {X Y : SSet} {f g : SSetHom X Y} (h : ∀ n (x : X.obj n), f.app x = g.app x) :
    f = g := by
  obtain ⟨f, _⟩ := f; obtain ⟨g, _⟩ := g
  have : @f = @g := by funext n x; exact h n x
  subst this; rfl

def incl (Y : CosimplicialTop) (X : SSet) {n : Nat} (x : X.obj n) : ContMap (Y.obj n) (geomReal Y X) where
  toFun y := Quot.mk _ ⟨n, x, y⟩
  isOpen_preimage hW := hW n x

theorem incl_rel (Y : CosimplicialTop) (X : SSet) {m n : Nat} (α : SimplexHom m n) (x : X.obj n)
    (y : (Y.obj m).Carrier) :
    (incl Y X (X.map α x)).toFun y = (incl Y X x).toFun ((Y.map α).toFun y) :=
  Quot.sound (RealRel.step α x y)

def toCO (Y : CosimplicialTop) (X : SSet) (W : (openFrame (geomReal Y X)).Carrier) : CompatOpen Y X where
  openAt n x := ⟨fun y => W.1 (Quot.mk _ ⟨n, x, y⟩), W.2 n x⟩
  compat α x y := by
    show W.1 ((incl Y X x).toFun ((Y.map α).toFun y)) ↔ W.1 ((incl Y X (X.map α x)).toFun y)
    rw [incl_rel]

def ofCO (Y : CosimplicialTop) (X : SSet) (U : CompatOpen Y X) : (openFrame (geomReal Y X)).Carrier :=
  ⟨Quot.lift (fun p => (U.openAt p.deg p.simplex).1 p.pt) (by
      intro a b h
      cases h with
      | step α x y => exact propext (U.compat α x y).symm),
    fun n x => (U.openAt n x).2⟩

def frameIso1 (Y : CosimplicialTop) (X : SSet) :
    FrameIso (openFrame (geomReal Y X)) (realFrame Y X) where
  toHom := {
    toFun := toCO Y X
    map_top := co_ext fun _ _ _ => Iff.rfl
    map_inf := fun _ _ => co_ext fun _ _ _ => Iff.rfl
    map_sSup := fun S => co_ext fun n x y => by
      constructor
      · rintro ⟨U, hSU, hU⟩
        exact ⟨_, ⟨toCO Y X U, ⟨U, hSU, rfl⟩, rfl⟩, hU⟩
      · rintro ⟨W, ⟨C, ⟨U, hSU, rfl⟩, rfl⟩, hW⟩
        exact ⟨U, hSU, hW⟩ }
  invHom := {
    toFun := ofCO Y X
    map_top := of_ext fun q => by induction q using Quot.ind; exact Iff.rfl
    map_inf := fun _ _ => of_ext fun q => by induction q using Quot.ind; exact Iff.rfl
    map_sSup := fun S => of_ext fun q => by
      induction q using Quot.ind
      constructor
      · rintro ⟨W, ⟨U, hSU, rfl⟩, hW⟩
        exact ⟨_, ⟨U, hSU, rfl⟩, hW⟩
      · rintro ⟨V, ⟨U, hSU, rfl⟩, hV⟩
        exact ⟨_, ⟨U, hSU, rfl⟩, hV⟩ }
  left_inv W := of_ext fun q => by induction q using Quot.ind; exact Iff.rfl
  right_inv U := co_ext fun _ _ _ => Iff.rfl

def toNerve (Y : CosimplicialTop) (X : SSet) (L : Frame) (φ : FrameHom L (openFrame (geomReal Y X))) :
    SSetHom X (locNerve Y L) where
  app x := FrameHom.comp (openFrameMap (incl Y X x)) φ
  natural α x := fh_ext fun a => of_ext fun y => by
    show (φ.toFun a).1 ((incl Y X (X.map α x)).toFun y) ↔
      (φ.toFun a).1 ((incl Y X x).toFun ((Y.map α).toFun y))
    rw [incl_rel]

def fromNerve (Y : CosimplicialTop) (X : SSet) (L : Frame) (ψ : SSetHom X (locNerve Y L)) :
    FrameHom L (openFrame (geomReal Y X)) where
  toFun a := ofCO Y X {
    openAt := fun n x => (ψ.app x).toFun a
    compat := fun α x y => by rw [ψ.natural α x]; exact Iff.rfl }
  map_top := of_ext fun q => by
    induction q using Quot.ind with
    | mk p =>
      show ((ψ.app p.simplex).toFun L.top).1 p.pt ↔ True
      rw [(ψ.app p.simplex).map_top]; exact Iff.rfl
  map_inf a b := of_ext fun q => by
    induction q using Quot.ind with
    | mk p =>
      show ((ψ.app p.simplex).toFun (L.inf a b)).1 p.pt ↔
        ((ψ.app p.simplex).toFun a).1 p.pt ∧ ((ψ.app p.simplex).toFun b).1 p.pt
      rw [(ψ.app p.simplex).map_inf]; exact Iff.rfl
  map_sSup S := of_ext fun q => by
    induction q using Quot.ind with
    | mk p =>
      show ((ψ.app p.simplex).toFun (L.sSup S)).1 p.pt ↔ _
      rw [(ψ.app p.simplex).map_sSup]
      constructor
      · rintro ⟨U, ⟨b, hb, rfl⟩, hU⟩
        exact ⟨_, ⟨b, hb, rfl⟩, hU⟩
      · rintro ⟨V, ⟨b, hb, rfl⟩, hV⟩
        exact ⟨_, ⟨b, hb, rfl⟩, hV⟩

def toSing (Y : CosimplicialTop) (X : SSet) (Z : TopSpace) (f : ContMap (geomReal Y X) Z) :
    SSetHom X (singSSet Y Z) where
  app x := ContMap.comp f (incl Y X x)
  natural α x := cm_ext fun y => by
    show f.toFun ((incl Y X (X.map α x)).toFun y) = f.toFun ((incl Y X x).toFun ((Y.map α).toFun y))
    rw [incl_rel]

def fromSing (Y : CosimplicialTop) (X : SSet) (Z : TopSpace) (g : SSetHom X (singSSet Y Z)) :
    ContMap (geomReal Y X) Z where
  toFun := Quot.lift (fun p => (g.app p.simplex).toFun p.pt) (by
    intro a b h
    cases h with
    | step α x y =>
      show (g.app (X.map α x)).toFun y = (g.app x).toFun ((Y.map α).toFun y)
      rw [g.natural α x]; rfl)
  isOpen_preimage hU n x := (g.app x).isOpen_preimage hU

def homeoRep (Y : CosimplicialTop) (k : Nat) : Homeo (geomReal Y (representableSSet k)) (Y.obj k) where
  toMap := {
    toFun := Quot.lift (fun p => (Y.map p.simplex).toFun p.pt) (by
      intro a b h
      cases h with
      | step α x y =>
        show (Y.map (simplexComp x α)).toFun y = (Y.map x).toFun ((Y.map α).toFun y)
        exact Y.map_comp x α y)
    isOpen_preimage := fun hU n x => (Y.map x).isOpen_preimage hU }
  invMap := incl Y (representableSSet k) (simplexId k)
  left_inv q := by
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨n, x, y⟩ := p
      exact (Quot.sound (RealRel.step (Y := Y) (X := representableSSet k) x (simplexId k) y)).symm
  right_inv y := Y.map_id k y

def frameIsoOfHomeo {A B : TopSpace} (h : Homeo A B) : FrameIso (openFrame A) (openFrame B) where
  toHom := openFrameMap h.invMap
  invHom := openFrameMap h.toMap
  left_inv W := of_ext fun q => by
    show W.1 (h.invMap.toFun (h.toMap.toFun q)) ↔ W.1 q
    rw [h.left_inv]
  right_inv W := of_ext fun q => by
    show W.1 (h.toMap.toFun (h.invMap.toFun q)) ↔ W.1 q
    rw [h.right_inv]

def ptHom (Z : TopSpace) (z : Z.Carrier) : FrameHom (openFrame Z) propFrame where
  toFun U := U.1 z
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := propext ⟨fun ⟨U, hSU, hU⟩ => ⟨_, ⟨U, hSU, rfl⟩, hU⟩,
    by rintro ⟨p, ⟨U, hSU, rfl⟩, h⟩; exact ⟨U, hSU, h⟩⟩

def evHom (Z : TopSpace) (W : TopSpace) (φ : FrameHom (openFrame Z) (openFrame W)) (y : W.Carrier) :
    FrameHom (openFrame Z) propFrame where
  toFun U := (φ.toFun U).1 y
  map_top := by rw [φ.map_top]; rfl
  map_inf a b := by rw [φ.map_inf]; rfl
  map_sSup S := by
    rw [φ.map_sSup]
    apply propext
    constructor
    · rintro ⟨U, ⟨x, hx, rfl⟩, h⟩; exact ⟨_, ⟨x, hx, rfl⟩, h⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, h⟩; exact ⟨_, ⟨x, hx, rfl⟩, h⟩

theorem fin2_key : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b := by decide

theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

end OMA.P_mo_142126

open OMA.S_mo_142126 OMA.P_mo_142126

/-- Explicit (co)end constructions: realization frame = compatible families, Yoneda, sobriety points. -/
theorem OMA.solution : type_of% @OMA.S_mo_142126.main := by
  refine ⟨fun Y X => ⟨frameIso1 Y X⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y
    refine ⟨fun X L φ => toNerve Y X L φ, fun X L ψ => fromNerve Y X L ψ, ?_, ?_, ?_, ?_⟩
    · intro X L φ
      exact fh_ext fun a => of_ext fun q => by induction q using Quot.ind; exact Iff.rfl
    · intro X L ψ
      exact ss_ext fun n x => fh_ext fun a => of_ext fun y => Iff.rfl
    · intro X₁ X₂ f L φ
      exact ss_ext fun n x => fh_ext fun a => of_ext fun y => Iff.rfl
    · intro X L₁ L₂ g φ
      exact ss_ext fun n x => fh_ext fun a => of_ext fun y => Iff.rfl
  · intro Y X Z
    refine ⟨toSing Y X Z, fromSing Y X Z, ?_, ?_⟩
    · intro f
      exact cm_ext fun q => by induction q using Quot.ind; rfl
    · intro g
      exact ss_ext fun n x => cm_ext fun y => rfl
  · intro Y k
    exact ⟨⟨homeoRep Y k⟩, ⟨frameIsoOfHomeo (homeoRep Y k)⟩⟩
  · intro Y Z hZ n
    refine ⟨fun f₁ f₂ h => ?_, fun φ => ?_⟩
    · apply cm_ext
      intro y
      obtain ⟨z, _, hu⟩ := hZ (ptHom Z (f₁.toFun y))
      have e1 := hu (f₁.toFun y) (fun U => Iff.rfl)
      have e2 := hu (f₂.toFun y) (fun U => by
        have := congrArg (fun h : FrameHom (openFrame Z) (openFrame (Y.obj n)) => (h.toFun U).1 y) h
        exact (iff_of_eq this))
      rw [e1, e2]
    · have hc := fun y => hZ (evHom Z (Y.obj n) φ y)
      let f : (Y.obj n).Carrier → Z.Carrier := fun y => Classical.choose (hc y)
      have hf : ∀ y U, (φ.toFun U).1 y ↔ U.1 (f y) := fun y U => (Classical.choose_spec (hc y)).1 U
      refine ⟨⟨f, fun {U} hU => ?_⟩, ?_⟩
      · have : (fun y => U (f y)) = (φ.toFun ⟨U, hU⟩).1 := funext fun y => propext (hf y ⟨U, hU⟩).symm
        rw [this]; exact (φ.toFun ⟨U, hU⟩).2
      · exact fh_ext fun U => of_ext fun y => (hf y U).symm
  · refine ⟨?_, ?_, ?_⟩
    · intro φ
      let U1 : (openFrame (alexandrovSimplex 1)).Carrier :=
        ⟨fun i => i = (1 : Fin 2), fun i j hij hi => by
          have hj := fin2_cases j
          rcases hj with hj | hj
          · subst hi hj; exact absurd hij (by decide)
          · exact hj⟩
      have hcases : ∀ U : (openFrame (alexandrovSimplex 1)).Carrier,
          U = (openFrame (alexandrovSimplex 1)).top ∨ U = U1 ∨
            U = (openFrame (alexandrovSimplex 1)).sSup (fun _ => False) := by
        intro U
        by_cases h0 : U.1 (0 : Fin 2)
        · left; exact of_ext fun i => ⟨fun _ => trivial, fun _ => U.2 (0 : Fin 2) i (Fin.zero_le _) h0⟩
        · by_cases h1 : U.1 (1 : Fin 2)
          · right; left
            refine of_ext fun i => ⟨fun hi => ?_, fun hi => ?_⟩
            · show i = (1 : Fin 2)
              rcases fin2_cases i with rfl | rfl
              · exact absurd hi h0
              · rfl
            · have : i = (1 : Fin 2) := hi
              subst this; exact h1
          · right; right
            refine of_ext fun i => ⟨fun hi => ?_, fun ⟨_, h, _⟩ => h.elim⟩
            rcases fin2_cases i with rfl | rfl
            · exact absurd hi h0
            · exact absurd hi h1
      have hbot : φ.toFun ((openFrame (alexandrovSimplex 1)).sSup (fun _ => False)) ↔ False := by
        rw [φ.map_sSup]
        exact ⟨fun ⟨_, ⟨_, h, _⟩, _⟩ => h.elim, False.elim⟩
      have htop : φ.toFun (openFrame (alexandrovSimplex 1)).top ↔ True := by
        rw [φ.map_top]; exact Iff.rfl
      let z : Fin 2 := @ite _ (φ.toFun U1) (Classical.propDecidable _) 1 0
      have hz : ∀ U, φ.toFun U ↔ U.1 z := by
        intro U
        rcases hcases U with rfl | rfl | rfl
        · exact htop.trans ⟨fun _ => trivial, fun _ => trivial⟩
        · show φ.toFun U1 ↔ z = (1 : Fin 2)
          rcases Classical.em (φ.toFun U1) with h | h
          · rw [show z = 1 from if_pos h]; exact iff_of_true h rfl
          · rw [show z = 0 from if_neg h]; exact iff_of_false h (by decide)
        · exact hbot.trans ⟨False.elim, fun ⟨_, h, _⟩ => h.elim⟩
      refine ⟨z, hz, fun z' hz' => ?_⟩
      have key : z' = (1 : Fin 2) ↔ z = (1 : Fin 2) := ((hz' U1).symm.trans (hz U1))
      exact fin2_key z' z key
    · intro hS
      obtain ⟨z, _, hu⟩ := hS (ptHom indiscreteBool true)
      have h1 := hu true (fun U => Iff.rfl)
      have h2 := hu false (fun U => U.2.symm)
      exact Bool.noConfusion (h1.trans h2.symm : (true : Bool) = false)
    · let c : Bool → (singSSet stdOrderCosimp indiscreteBool).obj 0 := fun b =>
        { toFun := fun _ => b, isOpen_preimage := fun _ _ _ _ h => h }
      refine ⟨c true, c false, fun h => ?_, ?_⟩
      · have := congrArg (fun g : ContMap (alexandrovSimplex 0) indiscreteBool => g.toFun (0 : Fin 1)) h
        exact Bool.noConfusion (this : (true : Bool) = false)
      · exact fh_ext fun U => of_ext fun x => U.2.symm
