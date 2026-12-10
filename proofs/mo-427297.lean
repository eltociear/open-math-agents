import OMAStatements.S_mo_427297
import Mathlib

namespace OMA.P427297
open OMA.S_mo_427297

lemma hom_ext {P Q : Poly} {f g : PolyHom P Q} (h1 : ∀ i, f.onPos i = g.onPos i)
    (h2 : ∀ i (d : Q.Dir (f.onPos i)) (d' : Q.Dir (g.onPos i)), HEq d d' →
      f.onDir i d = g.onDir i d') : f = g := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨g1, g2⟩ := g
  have : f1 = g1 := funext h1
  subst this
  congr 1
  funext i d
  exact h2 i d d HEq.rfl

lemma onDir_id {P : Poly} {f : PolyHom P P} (h : f = polyId P) (i : P.Pos) (e : P.Dir i) :
    ∃ d : P.Dir (f.onPos i), f.onDir i d = e := by
  subst h
  exact ⟨e, rfl⟩

lemma p1 (P Q : Poly) :
    (∀ f : PolyHom P Q, natToPolyHom (polyHomToNat f) = f) ∧
    (∀ α : PolyNatTrans P Q, polyHomToNat (natToPolyHom α) = α) := by
  refine ⟨fun f => rfl, ?_⟩
  rintro ⟨app, nat⟩
  show PolyNatTrans.mk _ _ = PolyNatTrans.mk _ _
  congr 1
  funext X x
  obtain ⟨i, g⟩ := x
  have h := nat g ⟨i, fun d => d⟩
  show (⟨(app (P.Dir i) ⟨i, fun d => d⟩).1,
      fun d => g ((app (P.Dir i) ⟨i, fun d => d⟩).2 d)⟩ : eval Q X) = _
  rw [show app X ⟨i, g⟩ = app X (evalMap P g ⟨i, fun d => d⟩) from rfl, h]
  generalize app (P.Dir i) ⟨i, fun d => d⟩ = y
  obtain ⟨j, k⟩ := y
  rfl

lemma p2 (P : Poly) : Function.Bijective (fun x : eval P PUnit => (x.1 : ev1 P)) := by
  constructor
  · rintro ⟨i, g⟩ ⟨j, h⟩ hij
    simp only at hij
    subst hij
    exact Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))
  · intro i
    exact ⟨⟨i, fun _ => PUnit.unit⟩, rfl⟩

lemma constHom_eq {P : Poly} {A : Type} (f g : PolyHom P (constPoly A))
    (h : f.onPos = g.onPos) : f = g :=
  hom_ext (fun i => congrFun h i) (fun _ d _ _ => PEmpty.elim d)

lemma fromConst_eq {A : Type} {Q : Poly} (f g : PolyHom (constPoly A) Q)
    (h : ∀ i, f.onPos i = g.onPos i)
    (h2 : ∀ i (d : Q.Dir (f.onPos i)) (d' : Q.Dir (g.onPos i)), HEq d d' →
      f.onDir i d = g.onDir i d') : f = g := hom_ext h h2

lemma ev0_ext {P : Poly} {x y : ev0 P} (h : x.1 = y.1) : x = y := by
  obtain ⟨i, g⟩ := x
  obtain ⟨j, k⟩ := y
  simp only at h
  subst h
  congr 1
  funext d
  exact (g d).elim

/-- position map for the decomposition -/
noncomputable def posOf (P : Poly) (i : P.Pos) : ev0 P ⊕ { i : P.Pos // Nonempty (P.Dir i) } := by
  classical
  exact if h : Nonempty (P.Dir i) then .inr ⟨i, h⟩ else .inl ⟨i, fun d => (h ⟨d⟩).elim⟩

def invPos (P : Poly) : ev0 P ⊕ { i : P.Pos // Nonempty (P.Dir i) } → P.Pos :=
  Sum.elim (fun x => x.1) (fun j => j.1)

lemma invPos_posOf (P : Poly) (i : P.Pos) : invPos P (posOf P i) = i := by
  unfold posOf
  split <;> rfl

lemma posOf_invPos (P : Poly) (s : ev0 P ⊕ { i : P.Pos // Nonempty (P.Dir i) }) :
    posOf P (invPos P s) = s := by
  rcases s with x | j
  · unfold posOf
    rw [dif_neg]
    · congr 1
      exact ev0_ext rfl
    · rintro ⟨d⟩
      exact (x.2 d).elim
  · unfold posOf
    rw [dif_pos (show Nonempty (P.Dir (invPos P (.inr j))) from j.2)]
    rfl

def back (P : Poly) : ∀ s : ev0 P ⊕ { i : P.Pos // Nonempty (P.Dir i) },
    (sumPoly (modS P) (nonConstPart P)).Dir s → P.Dir (invPos P s)
  | .inl _, e => PEmpty.elim e
  | .inr _, d => d

def fwd (P : Poly) : ∀ s : ev0 P ⊕ { i : P.Pos // Nonempty (P.Dir i) },
    P.Dir (invPos P s) → (sumPoly (modS P) (nonConstPart P)).Dir s
  | .inl x, d => x.2 d
  | .inr _, d => d

lemma back_heq (P : Poly) : ∀ s e, HEq (back P s e) e
  | .inl _, e => PEmpty.elim e
  | .inr _, _ => HEq.rfl

lemma fwd_heq (P : Poly) : ∀ s d, HEq (fwd P s d) d
  | .inl x, d => (x.2 d).elim
  | .inr _, _ => HEq.rfl

noncomputable def decTo (P : Poly) : PolyHom P (sumPoly (modS P) (nonConstPart P)) :=
  ⟨posOf P, fun i e => cast (congrArg P.Dir (invPos_posOf P i)) (back P (posOf P i) e)⟩

def decInv (P : Poly) : PolyHom (sumPoly (modS P) (nonConstPart P)) P :=
  ⟨invPos P, fun s d => fwd P s d⟩

lemma decomp (P : Poly) :
    Nonempty (PolyIso P (sumPoly (modS P) (nonConstPart P))) ∧
      IsEmpty (ev0 (nonConstPart P)) := by
  refine ⟨⟨⟨decTo P, decInv P, ?_, ?_⟩⟩, ⟨fun x => ?_⟩⟩
  · refine hom_ext (fun i => invPos_posOf P i) (fun i d d' hd => ?_)
    show cast _ (back P (posOf P i) (fwd P (posOf P i) d)) = d'
    exact eq_of_heq ((cast_heq _ _).trans ((back_heq P _ _).trans ((fwd_heq P _ _).trans hd)))
  · refine hom_ext (fun s => posOf_invPos P s) (fun s e e' he => ?_)
    rcases s with x | j
    · exact PEmpty.elim e'
    · show cast _ (back P (posOf P (invPos P (.inr j))) e) = e'
      exact eq_of_heq ((cast_heq _ _).trans ((back_heq P _ _).trans he))
  · obtain ⟨⟨i, ⟨d⟩⟩, g⟩ := x
    exact (g d).elim

lemma charL (P : Poly) :
    Nonempty (PolyIso (modL P) P) ↔ ∀ i : P.Pos, ∃ d₀ : P.Dir i, ∀ d : P.Dir i, d = d₀ := by
  constructor
  · rintro ⟨⟨t, s, _, h2⟩⟩ i
    refine ⟨s.onDir i PUnit.unit, fun e => ?_⟩
    obtain ⟨d, hd⟩ := onDir_id h2 i e
    exact hd.symm
  · intro hd
    choose d₀ hd using hd
    refine ⟨⟨⟨fun i => i, fun _ _ => PUnit.unit⟩, ⟨fun i => i, fun i _ => d₀ i⟩, rfl, ?_⟩⟩
    exact hom_ext (fun _ => rfl) (fun i d d' h => by
      show d₀ i = d'
      exact (hd i d').symm)

lemma charR (P : Poly) :
    Nonempty (PolyIso P (modR P)) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  constructor
  · rintro ⟨⟨t, s, h1, _⟩⟩ i
    refine ⟨fun e => ?_⟩
    obtain ⟨d, _⟩ := onDir_id h1 i e
    exact PEmpty.elim (s.onDir (t.onPos i) d)
  · intro hE
    refine ⟨⟨⟨fun i => i, fun _ e => PEmpty.elim e⟩, ⟨fun i => i, fun i d => (hE i).elim d⟩,
      ?_, ?_⟩⟩
    · exact hom_ext (fun _ => rfl) (fun i d _ _ => (hE i).elim d)
    · exact hom_ext (fun _ => rfl) (fun i d _ _ => PEmpty.elim d)

lemma charS (P : Poly) :
    Nonempty (PolyIso (modS P) P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i) := by
  constructor
  · rintro ⟨⟨t, s, _, h2⟩⟩ i
    refine ⟨fun e => ?_⟩
    obtain ⟨d, _⟩ := onDir_id h2 i e
    exact PEmpty.elim (t.onDir (s.onPos i) d)
  · intro hE
    refine ⟨⟨⟨fun x => x.1, fun x d => (hE x.1).elim d⟩,
      ⟨fun i => ⟨i, fun d => (hE i).elim d⟩, fun _ e => PEmpty.elim e⟩, ?_, ?_⟩⟩
    · exact hom_ext (fun x => ev0_ext rfl) (fun i d _ _ => PEmpty.elim d)
    · exact hom_ext (fun _ => rfl) (fun i d _ _ => (hE i).elim d)

lemma idem (P : Poly) :
    Nonempty (PolyIso (modL (modL P)) (modL P)) ∧
    Nonempty (PolyIso (modR (modR P)) (modR P)) ∧
    Nonempty (PolyIso (modS (modS P)) (modS P)) := by
  refine ⟨⟨⟨⟨fun i => i, fun _ d => d⟩, ⟨fun i => i, fun _ d => d⟩, rfl, rfl⟩⟩,
    ⟨⟨⟨fun i => i, fun _ d => d⟩, ⟨fun i => i, fun _ d => d⟩, rfl, rfl⟩⟩, ?_⟩
  refine ⟨⟨⟨fun x => x.1, fun _ e => PEmpty.elim e⟩,
    ⟨fun a => ⟨a, fun e => PEmpty.elim e⟩, fun _ e => PEmpty.elim e⟩, ?_, ?_⟩⟩
  · refine hom_ext (fun x => ?_) (fun i d _ _ => PEmpty.elim d)
    obtain ⟨a, g⟩ := x
    show (⟨a, fun e => PEmpty.elim e⟩ : Σ _ : ev0 P, PEmpty → PEmpty) = ⟨a, g⟩
    congr 1
    funext e
    exact PEmpty.elim e
  · exact hom_ext (fun _ => rfl) (fun i d _ _ => PEmpty.elim d)

end OMA.P427297

open OMA.S_mo_427297 OMA.P427297 in
/-- Unfold the definitions: Yoneda via naturality at the generic element, adjunctions are
definitional up to functions out of empty types, and the modal characterisations and the
constant/non-constant splitting are built explicitly. -/
theorem OMA.solution : type_of% @OMA.S_mo_427297.main := by
  refine ⟨p1, p2, fun A P => ⟨fun f => rfl, fun g => rfl⟩, fun h k f => rfl,
    fun P A => ⟨fun f => constHom_eq _ _ rfl, fun g => rfl⟩, fun k h f => rfl,
    fun A P => ⟨fun f => rfl, fun g => rfl⟩, ?_, ?_, ?_, ⟨fun x => PEmpty.elim x.1⟩, ?_,
    ⟨fun x => PEmpty.elim x⟩, fun P Q => ⟨rfl, rfl⟩, fun A => ⟨fun x => PEmpty.elim (x.2 PUnit.unit)⟩,
    ?_, ?_, fun f x => rfl, ?_, ?_, ?_, idem, fun P => ⟨charL P, charR P, charS P⟩, decomp⟩
  · -- naturality of ev0 adjunction
    intro A B P Q h k f
    funext b
    exact ev0_ext rfl
  · intro A B
    refine ⟨fun f g hfg => congrArg PolyHom.onPos hfg, fun φ => ⟨φ.onPos, rfl⟩⟩
  · intro A B
    refine ⟨fun f g hfg => congrArg PolyHom.onPos hfg, fun φ => ⟨φ.onPos, constHom_eq _ _ rfl⟩⟩
  · intro P Q
    refine ⟨fun x => match x with
      | ⟨.inl i, g⟩ => .inl ⟨i, g⟩
      | ⟨.inr j, g⟩ => .inr ⟨j, g⟩,
      fun y => match y with
      | .inl ⟨i, g⟩ => ⟨.inl i, g⟩
      | .inr ⟨j, g⟩ => ⟨.inr j, g⟩, ?_, ?_⟩
    · rintro ⟨i | j, g⟩ <;> rfl
    · rintro (⟨i, g⟩ | ⟨j, g⟩) <;> rfl
  · intro A
    refine ⟨⟨fun x y hxy => ev0_ext hxy, fun a => ⟨⟨a, fun e => e⟩, rfl⟩⟩, rfl, rfl⟩
  · intro P x y hxy
    exact ev0_ext hxy
  · intro P
    constructor
    · rintro ⟨_, hsurj⟩ i
      obtain ⟨⟨j, g⟩, rfl⟩ := hsurj i
      exact ⟨fun d => PEmpty.elim (g d)⟩
    · intro hE
      refine ⟨fun x y hxy => ev0_ext hxy, fun i => ⟨⟨i, fun d => (hE i).elim d⟩, rfl⟩⟩
  · intro P Q
    exact ⟨fun f => ⟨f.onPos, fun _ e => PEmpty.elim e⟩, fun g => ⟨g.onPos, fun _ _ => PUnit.unit⟩,
      fun f => rfl, fun g => constHom_eq _ _ rfl⟩
  · intro P Q
    refine ⟨fun f => ⟨fun a => ⟨f.onPos a, f.onDir a⟩, fun _ e => PEmpty.elim e⟩,
      fun g => ⟨fun a => (g.onPos a).1, fun a d => (g.onPos a).2 d⟩, fun f => rfl,
      fun g => constHom_eq _ _ rfl⟩
