import OMAStatements.S_mo_216314

namespace OMA.P_mo_216314
open OMA.S_mo_216314

universe u

lemma isOpen_const (X : TopSpace.{u}) (P : Prop) : X.IsOpen (fun _ => P) := by
  by_cases hP : P
  · have e : (fun _ : X.carrier => P) = fun _ => True := funext fun _ => propext ⟨fun _ => trivial, fun _ => hP⟩
    rw [e]; exact X.isOpen_univ
  · have h := X.isOpen_sUnion (fun _ => False) (fun _ h => h.elim)
    have e : (fun x : X.carrier => ∃ U : X.carrier → Prop, False ∧ U x) = fun _ => P :=
      funext fun _ => propext ⟨fun ⟨_, h, _⟩ => h.elim, fun h => (hP h).elim⟩
    rw [e] at h; exact h

/-- Adjoin a generic point `none` whose only neighbourhood is everything. -/
def ext (X : TopSpace.{u}) : TopSpace.{u} where
  carrier := Option X.carrier
  IsOpen V := (∀ y, V y) ∨ (¬ V none ∧ X.IsOpen (fun x => V (some x)))
  isOpen_univ := Or.inl fun _ => trivial
  isOpen_inter U V hU hV := by
    rcases hU with hU | ⟨hU1, hU2⟩
    · rcases hV with hV | ⟨hV1, hV2⟩
      · exact Or.inl fun y => ⟨hU y, hV y⟩
      · right
        refine ⟨fun h => hV1 h.2, ?_⟩
        have e : (fun x => U (some x) ∧ V (some x)) = (fun x => V (some x)) :=
          funext fun x => propext ⟨And.right, fun h => ⟨hU _, h⟩⟩
        rw [e]; exact hV2
    · right
      refine ⟨fun h => hU1 h.1, ?_⟩
      rcases hV with hV | ⟨hV1, hV2⟩
      · have e : (fun x => U (some x) ∧ V (some x)) = (fun x => U (some x)) :=
          funext fun x => propext ⟨And.left, fun h => ⟨h, hV _⟩⟩
        rw [e]; exact hU2
      · exact X.isOpen_inter _ _ hU2 hV2
  isOpen_sUnion F hF := by
    by_cases hall : ∃ U, F U ∧ ∀ y, U y
    · obtain ⟨U, hU, hU'⟩ := hall
      exact Or.inl fun y => ⟨U, hU, hU' y⟩
    · have hF' : ∀ U, F U → ¬ U none ∧ X.IsOpen (fun x => U (some x)) := by
        intro U hU
        rcases hF U hU with h | h
        · exact (hall ⟨U, hU, h⟩).elim
        · exact h
      right
      refine ⟨fun ⟨U, hU, h⟩ => (hF' U hU).1 h, ?_⟩
      have h := X.isOpen_sUnion (fun W => ∃ U, F U ∧ W = fun x => U (some x))
        (fun W ⟨U, hU, e⟩ => e ▸ (hF' U hU).2)
      have e : (fun x => ∃ W, (∃ U, F U ∧ W = fun x => U (some x)) ∧ W x) =
          (fun x => ∃ U, F U ∧ U (some x)) := by
        funext x
        apply propext
        constructor
        · rintro ⟨W, ⟨U, hU, rfl⟩, hx⟩; exact ⟨U, hU, hx⟩
        · rintro ⟨U, hU, hx⟩; exact ⟨_, ⟨U, hU, rfl⟩, hx⟩
      rw [e] at h; exact h

lemma extD (X : TopSpace.{u}) : IsDSpace (ext X) := by
  intro N hN
  obtain ⟨U, hU, hUn, hUN⟩ := hN none
  have hall : ∀ y, N none y := by
    rcases hU with h | h
    · exact fun y => hUN y (h y)
    · exact (h.1 hUn).elim
  refine ⟨fun y => y = none, ?_, ?_, fun y => ⟨none, rfl, hall y⟩⟩
  · right
    refine ⟨fun h => h rfl, ?_⟩
    have e : (fun x : X.carrier => ¬ (some x = none)) = fun _ => True :=
      funext fun x => propext ⟨fun _ => trivial, fun _ h => Option.some_ne_none _ h⟩
    show X.IsOpen (fun x : X.carrier => ¬ (some x = none))
    rw [e]; exact X.isOpen_univ
  · intro x hx
    exact ⟨fun _ => True, (ext X).isOpen_univ, trivial, fun y hy _ => hy.trans hx.symm⟩

def Pt : TopSpace.{u} where
  carrier := PUnit.{u+1}
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

def Ind : TopSpace.{u} where
  carrier := ULift.{u} Bool
  IsOpen V := (∀ x, V x) ∨ (∀ x, ¬ V x)
  isOpen_univ := Or.inl fun _ => trivial
  isOpen_inter U V hU hV := by
    rcases hU with hU | hU
    · rcases hV with hV | hV
      · exact Or.inl fun x => ⟨hU x, hV x⟩
      · exact Or.inr fun x h => hV x h.2
    · exact Or.inr fun x h => hU x h.1
  isOpen_sUnion F hF := by
    by_cases h : ∃ U, F U ∧ ∀ x, U x
    · obtain ⟨U, hU, h⟩ := h
      exact Or.inl fun x => ⟨U, hU, h x⟩
    · refine Or.inr fun x ⟨U, hU, hx⟩ => ?_
      rcases hF U hU with h' | h'
      · exact h ⟨U, hU, h'⟩
      · exact h' x hx

lemma notD : ¬ IsDSpace Ind.{u} := by
  intro h
  obtain ⟨D, hcl, hdis, hcov⟩ := h (fun _ _ => True)
    (fun _ => ⟨fun _ => True, Or.inl fun _ => trivial, trivial, fun _ _ => trivial⟩)
  rcases hcl with h1 | h1
  · obtain ⟨x, hx, -⟩ := hcov ⟨true⟩
    exact h1 x hx
  · obtain ⟨U, hU, hUx, hU'⟩ := hdis ⟨true⟩ (Classical.not_not.mp (h1 _))
    rcases hU with hU | hU
    · have := hU' ⟨false⟩ (Classical.not_not.mp (h1 _)) (hU _)
      cases this
    · exact hU _ hUx

lemma cont_comp {X Y Z : TopSpace.{u}} {f : X.carrier → Y.carrier} {g : Y.carrier → Z.carrier}
    (hf : Continuous X Y f) (hg : Continuous Y Z g) : Continuous X Z (fun x => g (f x)) :=
  fun U hU => hf _ (hg U hU)

lemma cont_const {X Y : TopSpace.{u}} (c : Y.carrier) : Continuous X Y (fun _ => c) :=
  fun U _ => isOpen_const X (U c)

theorem isD_of_refl (X XD : TopSpace.{u}) (eps : X.carrier → XD.carrier) (hD : IsDSpace XD)
    (hc : Continuous X XD eps)
    (hu : ∀ (Z : TopSpace.{u}), IsDSpace Z →
      ∀ (f : X.carrier → Z.carrier), Continuous X Z f →
        ∃! (fD : XD.carrier → Z.carrier), Continuous XD Z fD ∧ ∀ x, fD (eps x) = f x) :
    IsDSpace X := by
  have hi : Continuous X (ext X) (fun x => (some x : Option X.carrier)) := by
    intro V hV
    rcases hV with h | ⟨_, h⟩
    · have e : (fun x : X.carrier => V (some x)) = fun _ => True :=
        funext fun x => propext ⟨fun _ => trivial, fun _ => h _⟩
      show X.IsOpen (fun x : X.carrier => V (some x))
      rw [e]; exact X.isOpen_univ
    · exact h
  obtain ⟨iD, ⟨hiDc, hiD⟩, -⟩ := hu (ext X) (extD X) _ hi
  let fm : (ext X).carrier → (ext Pt.{u}).carrier := fun y => Option.map (fun _ => PUnit.unit) y
  have hfm : Continuous (ext X) (ext Pt.{u}) fm := by
    intro V hV
    rcases hV with h | ⟨h1, _⟩
    · exact Or.inl fun y => h _
    · right
      exact ⟨h1, isOpen_const X (V (some PUnit.unit))⟩
  obtain ⟨_, _, huniq⟩ := hu (ext Pt.{u}) (extD Pt.{u}) (fun _ => some PUnit.unit) (cont_const _)
  have heq : (fun w => fm (iD w)) = fun _ => some PUnit.unit := by
    have a := huniq (fun w => fm (iD w)) ⟨cont_comp hiDc hfm, fun x => by
      show Option.map _ (iD (eps x)) = _
      rw [hiD x]; rfl⟩
    have b := huniq (fun _ => some PUnit.unit) ⟨cont_const _, fun _ => rfl⟩
    exact a.trans b.symm
  have hsome : ∀ w, ∃ x, iD w = some x := by
    intro w
    have := congrFun heq w
    revert this
    show Option.map (fun _ => PUnit.unit) (iD w : Option X.carrier) = some PUnit.unit →
      ∃ x, (iD w : Option X.carrier) = some x
    generalize (iD w : Option X.carrier) = o
    intro h
    cases o with
    | none => exact absurd h.symm (Option.some_ne_none _)
    | some x => exact ⟨x, rfl⟩
  let r : XD.carrier → X.carrier := fun w => Classical.choose (hsome w)
  have hr : ∀ w, iD w = some (r w) := fun w => Classical.choose_spec (hsome w)
  have hrc : Continuous XD X r := by
    intro U hU
    let V : (ext X).carrier → Prop := fun y => ∃ x, y = some x ∧ U x
    have hV : (ext X).IsOpen V := by
      right
      refine ⟨fun ⟨x, hx, _⟩ => Option.some_ne_none x hx.symm, ?_⟩
      have e : (fun x : X.carrier => V (some x)) = U :=
        funext fun x => propext ⟨fun ⟨y, hy, hU⟩ => (Option.some_inj.mp hy) ▸ hU,
          fun h => ⟨x, rfl, h⟩⟩
      show X.IsOpen (fun x : X.carrier => V (some x))
      rw [e]; exact hU
    have h := hiDc V hV
    have e : (fun w => V (iD w)) = fun w => U (r w) := by
      funext w
      apply propext
      rw [hr w]
      constructor
      · rintro ⟨x, hx, hU⟩; exact (Option.some_inj.mp hx) ▸ hU
      · intro h; exact ⟨r w, rfl, h⟩
    rw [e] at h; exact h
  have hre : ∀ x, r (eps x) = x := by
    intro x
    have := (hr (eps x)).symm.trans (hiD x)
    exact Option.some_inj.mp this
  have her : ∀ w, eps (r w) = w := by
    obtain ⟨_, _, hu2⟩ := hu XD hD eps hc
    have a := hu2 (fun w => eps (r w)) ⟨cont_comp hrc hc, fun x => by show eps (r (eps x)) = eps x; rw [hre]⟩
    have b := hu2 (fun w => w) ⟨fun U hU => hU, fun _ => rfl⟩
    intro w
    exact congrFun (a.trans b.symm) w
  intro N hN
  obtain ⟨D', hcl, hdis, hcov⟩ := hD (fun w v => N (r w) (r v)) (by
    intro w
    obtain ⟨U, hU, hUx, hUN⟩ := hN (r w)
    exact ⟨fun v => U (r v), hrc U hU, hUx, fun y hy => hUN _ hy⟩)
  refine ⟨fun x => D' (eps x), hc _ hcl, ?_, ?_⟩
  · intro x hx
    obtain ⟨U, hU, hUx, hU'⟩ := hdis (eps x) hx
    exact ⟨fun y => U (eps y), hc U hU, hUx, fun y hy hUy => by
      have := hU' (eps y) hy hUy
      rw [← hre y, this, hre x]⟩
  · intro y
    obtain ⟨w, hw, hNw⟩ := hcov (eps y)
    refine ⟨r w, by show D' (eps (r w)); rw [her]; exact hw, ?_⟩
    have := hNw
    rw [hre] at this
    exact this

end OMA.P_mo_216314

open OMA.P_mo_216314 in
/-- If Ind (the indiscrete two-point space) had a D-reflection, comparing with the D-space obtained by
adjoining a generic point and with the Sierpinski space forces Ind to be a D-space, which it is not. -/
theorem OMA.solution : type_of% @OMA.S_mo_216314.main := by
  intro h
  obtain ⟨XD, eps, hD, hc, hu⟩ := h Ind
  exact notD (isD_of_refl Ind XD eps hD hc hu)
