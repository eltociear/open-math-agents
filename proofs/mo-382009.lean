import OMAStatements.S_mo_382009
import Mathlib

namespace OMA.P_mo_382009
open OMA.S_mo_382009

section
variable {G X : Type} (A : GroupAct G X)

theorem inv_inv (g : G) : A.inv (A.inv g) = g := by
  have h := A.mul_assoc (A.inv (A.inv g)) (A.inv g) g
  rw [A.mul_left_inv (A.inv g), A.one_mul, A.mul_left_inv g, A.mul_one] at h
  exact h.symm

theorem act_inv_act (g : G) (x : X) : A.act (A.inv g) (A.act g x) = x := by
  rw [← A.act_mul, A.mul_left_inv, A.act_one]

theorem act_act_inv (g : G) (x : X) : A.act g (A.act (A.inv g) x) = x := by
  rw [← A.act_mul, A.mul_right_inv, A.act_one]

def isoRefl {L : RelLang} (M : StructIn L X) : Iso M M :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

def actIso (g : G) {L : RelLang} (M : StructIn L X) : Iso M (actStruct A g M) where
  toFun a := ⟨A.act g a.val, by
    show M.Dom (A.act (A.inv g) (A.act g a.val))
    rw [act_inv_act]; exact a.2⟩
  invFun b := ⟨A.act (A.inv g) b.val, b.2⟩
  left_inv a := Subtype.ext (act_inv_act A g a.val)
  right_inv b := Subtype.ext (act_act_inv A g b.val)
  map_rel r v := by
    show M.interp r (fun i => A.act (A.inv g) (A.act g (v i).val)) ↔ _
    simp only [act_inv_act]

def transport {L : RelLang} (M : StructIn L X) (D' : X → Prop)
    (e : Bij { x : X // M.Dom x } { y : X // D' y }) : StructIn L X where
  Dom := D'
  interp {k} r w := ∃ v : Fin k → { x : X // M.Dom x },
    (∀ i, (e.toFun (v i)).val = w i) ∧ M.interp r (fun i => (v i).val)

theorem e_inj {α β : Type} (e : Bij α β) {a b : α} (h : e.toFun a = e.toFun b) : a = b := by
  rw [← e.left_inv a, h, e.left_inv]

def transportIso {L : RelLang} (M : StructIn L X) (D' : X → Prop)
    (e : Bij { x : X // M.Dom x } { y : X // D' y }) : Iso M (transport M D' e) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel r v := by
    constructor
    · rintro ⟨u, hu, h⟩
      have : u = v := funext fun i => e_inj e (Subtype.ext (hu i))
      subst this; exact h
    · intro h; exact ⟨v, fun _ => rfl, h⟩

theorem to_inv_val {L : RelLang} {M N : StructIn L X} (φ : Iso M N) (y : { y : X // N.Dom y }) :
    (φ.toFun (φ.invFun y)).val = y.val := by rw [φ.right_inv]

theorem inv_eq {L : RelLang} {M N : StructIn L X} (φ : Iso M N) {y : { y : X // N.Dom y }}
    {x : { x : X // M.Dom x }} (h : y.val = (φ.toFun x).val) : φ.invFun y = x := by
  rw [show y = φ.toFun x from Subtype.ext h, φ.left_inv]

theorem dom_act {L : RelLang} {N : StructIn L X} (hN : IsDefStruct A N) (g : G) (y : X)
    (hy : N.Dom y) : N.Dom (A.act g y) := by
  have := (hN (A.inv g)).1 y
  rw [inv_inv] at this
  exact this.2 hy

theorem rel_act {L : RelLang} {N : StructIn L X} (hN : IsDefStruct A N) (g : G) {k : Nat}
    (r : L.Rel k) (w : Fin k → X) (hw : ∀ i, N.Dom (w i)) :
    N.interp r (fun i => A.act g (w i)) ↔ N.interp r w := by
  have := (hN (A.inv g)).2 r w hw
  simp only [inv_inv] at this
  exact this

def conjIso {L : RelLang} {M N : StructIn L X} (φ : Iso M N) (hN : IsDefStruct A N) (g : G) :
    Iso M M where
  toFun x := φ.invFun ⟨A.act g (φ.toFun x).val, dom_act A hN g _ (φ.toFun x).2⟩
  invFun x := φ.invFun ⟨A.act (A.inv g) (φ.toFun x).val, dom_act A hN (A.inv g) _ (φ.toFun x).2⟩
  left_inv x := inv_eq φ (by simp only [to_inv_val, act_inv_act])
  right_inv x := inv_eq φ (by simp only [to_inv_val, act_act_inv])
  map_rel r v := by
    refine (φ.map_rel r _).symm.trans (Iff.trans ?_ (φ.map_rel r v))
    simp only [to_inv_val]
    exact rel_act A hN g r _ (fun i => (φ.toFun (v i)).2)

theorem upToIso {L : RelLang} (M : StructIn L X) : IsDefUpToIso A M := fun g => ⟨actIso A g M⟩

theorem embeds_copy {L : RelLang} (M : StructIn L X) (h : EmbedsInFixed A M) : HasDefCopy A M := by
  obtain ⟨D', hfix, ⟨e⟩⟩ := h
  refine ⟨transport M D' e, ⟨transportIso M D' e⟩, fun g => ⟨fun x => ?_, fun r v hv => ?_⟩⟩
  · show D' (A.act (A.inv g) x) ↔ D' x
    constructor
    · intro hx
      have hf := hfix _ hx g
      rw [act_act_inv] at hf
      rw [hf]; exact hx
    · intro hx; rw [hfix x hx (A.inv g)]; exact hx
  · have : (fun i => A.act (A.inv g) (v i)) = v := funext fun i => hfix _ (hv i) _
    rw [this]

theorem copy_iff_descent {L : RelLang} (M : StructIn L X) :
    HasDefCopy A M ↔ HasEquivDescent A M := by
  constructor
  · rintro ⟨N, ⟨φ⟩, hN⟩
    exact ⟨N.Dom, fun g x => (hN g).1 x, ⟨φ.toFun, φ.invFun, φ.left_inv, φ.right_inv⟩,
      conjIso A φ hN, fun g x => to_inv_val φ _⟩
  · rintro ⟨D', hinv, e, ρ, hρ⟩
    refine ⟨transport M D' e, ⟨transportIso M D' e⟩, fun g => ⟨hinv g, fun {k} r v hv => ?_⟩⟩
    obtain ⟨u, hvi⟩ : ∃ u : Fin k → { x : X // M.Dom x }, ∀ i, (e.toFun (u i)).val = v i :=
      ⟨fun i => e.invFun ⟨v i, hv i⟩, fun i => by rw [e.right_inv]⟩
    have hv' : (fun i => (e.toFun (u i)).val) = v := funext hvi
    subst hv'
    have hgv : (fun i => A.act (A.inv g) (e.toFun (u i)).val) =
        fun i => (e.toFun ((ρ (A.inv g)).toFun (u i))).val := funext fun i => by rw [hρ]
    rw [hgv]
    have key := (transportIso M D' e).map_rel r (fun i => (ρ (A.inv g)).toFun (u i))
    have key2 := (transportIso M D' e).map_rel r u
    have key3 := (ρ (A.inv g)).map_rel r u
    exact key.trans (key3.trans key2.symm)

theorem rigid_iff {L : RelLang} (M : StructIn L X) (hR : IsRigid M) :
    HasDefCopy A M ↔ EmbedsInFixed A M := by
  refine ⟨?_, embeds_copy A M⟩
  rintro ⟨N, ⟨φ⟩, hN⟩
  refine ⟨N.Dom, fun y hy g => ?_, ⟨⟨φ.toFun, φ.invFun, φ.left_inv, φ.right_inv⟩⟩⟩
  have h1 := hR (conjIso A φ hN g) (φ.invFun ⟨y, hy⟩)
  have h3 : (φ.toFun (φ.invFun ⟨y, hy⟩)).val = y := to_inv_val φ ⟨y, hy⟩
  have h2 : (φ.toFun ((conjIso A φ hN g).toFun (φ.invFun ⟨y, hy⟩))).val =
      A.act g (φ.toFun (φ.invFun ⟨y, hy⟩)).val := to_inv_val φ _
  rw [h1, h3] at h2
  exact h2.symm

end

def singL (X : Type) : RelLang := ⟨fun _ => X⟩

def singM (X : Type) (D : X → Prop) : StructIn (singL X) X :=
  ⟨D, fun {_} y v => ∀ i, v i = y⟩

theorem singRigid (X : Type) (D : X → Prop) : IsRigid (singM X D) := fun σ x =>
  Subtype.ext ((σ.map_rel (k := 1) (show (singL X).Rel 1 from x.val) (fun _ => x)).2
    (fun _ => rfl) 0)

def boolAct : GroupAct Bool Bool where
  one := false
  mul := xor
  inv := id
  act := xor
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide
  act_one := by decide
  act_mul := by decide

abbrev X7 : Type := ℕ ⊕ (Bool × Set ℕ)

def sumAct : GroupAct Bool X7 where
  one := false
  mul := xor
  inv := id
  act g := Sum.map id (fun p => (xor g p.1, p.2))
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide
  act_one x := by cases x <;> simp
  act_mul g h x := by cases x <;> simp

def getL : X7 → ℕ
  | Sum.inl n => n
  | Sum.inr _ => 0

theorem fixed_inl (y : X7) (h : IsFixed sumAct y) : y = Sum.inl (getL y) := by
  rcases y with n | ⟨b, s⟩
  · rfl
  · have := h true
    cases b <;> simp [sumAct] at this

def emptyL : RelLang := ⟨fun _ => Empty⟩

def M2 : StructIn emptyL X7 := ⟨fun x => x.isRight = true, fun {_} r _ => Empty.elim r⟩

end OMA.P_mo_382009

open OMA.P_mo_382009 OMA.S_mo_382009 in
/-- Transport structures along bijections; conjugate the action through an iso; rigidity forces
fixed points; Cantor for the uncountable example. -/
theorem OMA.solution : type_of% @OMA.S_mo_382009.main := by
  refine ⟨fun G X A L M => ⟨upToIso A M, fun h => ⟨M, ⟨isoRefl M⟩, h⟩⟩,
    fun G X A L M => copy_iff_descent A M,
    fun G X A L M hR => rigid_iff A M hR,
    fun G X A L M h => embeds_copy A M h,
    fun G X A L htriv M => ?_, ?_, ?_⟩
  · have hdef : IsDefStruct A M := fun g => ⟨fun x => by rw [htriv], fun r v _ => by simp only [htriv]⟩
    exact ⟨hdef, ⟨M, ⟨isoRefl M⟩, hdef⟩⟩
  · refine ⟨Bool, Bool, boolAct, singL Bool, singM Bool (fun _ => True), upToIso _ _,
      singRigid _ _, fun h => ?_⟩
    obtain ⟨D', hfix, ⟨e⟩⟩ := (rigid_iff boolAct _ (singRigid _ _)).1 h
    have := hfix _ (e.toFun ⟨true, trivial⟩).2 true
    revert this
    generalize (e.toFun ⟨true, trivial⟩).val = b
    cases b <;> decide
  · refine ⟨Bool, X7, sumAct, Sum.inl, (fun n g => (rfl : sumAct.act g (Sum.inl n) = Sum.inl n)), fun m n h => Sum.inl.inj h, ?_, ?_⟩
    · rintro L M P ⟨e⟩
      apply embeds_copy
      refine ⟨fun y => ∃ n, P n ∧ y = Sum.inl n, ?_, ⟨?_⟩⟩
      · rintro y ⟨n, -, rfl⟩ g; rfl
      · exact
          { toFun := fun x => ⟨Sum.inl (e.toFun x).val, _, (e.toFun x).2, rfl⟩
            invFun := fun y => e.invFun ⟨getL y.val, by obtain ⟨n, hn, h⟩ := y.2; rw [h]; exact hn⟩
            left_inv := fun x => e.left_inv x
            right_inv := by
              rintro ⟨y, n, hn, rfl⟩
              apply Subtype.ext
              show Sum.inl (e.toFun (e.invFun _)).val = Sum.inl n
              rw [e.right_inv]; rfl }
    · refine ⟨singL X7, singM X7 (fun x => x.isRight = true), emptyL, M2, fun x => Iff.rfl,
        upToIso _ _, singRigid _ _, fun h => ?_, ⟨M2, ⟨isoRefl M2⟩, fun g => ⟨fun x => ?_,
          fun r _ _ => Empty.elim r⟩⟩⟩
      · obtain ⟨D', hfix, ⟨e⟩⟩ := (rigid_iff sumAct _ (singRigid _ _)).1 h
        let f : Set ℕ → ℕ := fun s =>
          getL (e.toFun ⟨Sum.inr (true, s), rfl⟩).val
        apply Function.cantor_injective f
        intro s t hst
        have hs := fixed_inl _ (hfix _ (e.toFun ⟨Sum.inr (true, s), rfl⟩).2)
        have ht := fixed_inl _ (hfix _ (e.toFun ⟨Sum.inr (true, t), rfl⟩).2)
        have hst' : (e.toFun ⟨Sum.inr (true, s), rfl⟩) = e.toFun ⟨Sum.inr (true, t), rfl⟩ := by
          apply Subtype.ext
          rw [hs, ht]
          exact congrArg Sum.inl hst
        have := congrArg Subtype.val (e_inj e hst')
        simpa using this
      · cases x <;> exact Iff.rfl
