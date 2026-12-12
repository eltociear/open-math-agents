import OMAStatements.S_mo_509728
open OMA.S_mo_509728

namespace OMA.S_mo_509728

lemma sound {a b : Formula} (h : Entails a b) (H : HeytingAlg) (val : Nat → H.Carrier) :
    H.le (eval H val a) (eval H val b) := by
  induction h with
  | refl a => exact H.le_refl _
  | trans _ _ ih1 ih2 => exact H.le_trans ih1 ih2
  | bot_elim a => exact H.bot_le _
  | top_intro a => exact H.le_top _
  | and_elim_l a b => exact H.inf_le_left _ _
  | and_elim_r a b => exact H.inf_le_right _ _
  | and_intro _ _ ih1 ih2 => exact H.le_inf ih1 ih2
  | or_intro_l a b => exact H.le_sup_left _ _
  | or_intro_r a b => exact H.le_sup_right _ _
  | or_elim _ _ ih1 ih2 => exact H.sup_le ih1 ih2
  | imp_intro _ ih => exact H.le_himp_iff.mpr ih
  | imp_elim _ ih => exact H.le_himp_iff.mp ih

def fSetoid : Setoid Formula where
  r a b := Entails a b ∧ Entails b a
  iseqv := ⟨fun a => ⟨Entails.refl a, Entails.refl a⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨Entails.trans h1.1 h2.1, Entails.trans h2.2 h1.2⟩⟩

lemma and_mono {a b a' b' : Formula} (h1 : Entails a a') (h2 : Entails b b') :
    Entails (Formula.and a b) (Formula.and a' b') :=
  Entails.and_intro (Entails.trans (Entails.and_elim_l a b) h1)
    (Entails.trans (Entails.and_elim_r a b) h2)

lemma or_mono {a b a' b' : Formula} (h1 : Entails a a') (h2 : Entails b b') :
    Entails (Formula.or a b) (Formula.or a' b') :=
  Entails.or_elim (Entails.trans h1 (Entails.or_intro_l a' b'))
    (Entails.trans h2 (Entails.or_intro_r a' b'))

lemma imp_mono {a b a' b' : Formula} (h1 : Entails a' a) (h2 : Entails b b') :
    Entails (Formula.imp a b) (Formula.imp a' b') :=
  Entails.imp_intro (Entails.trans
    (Entails.trans (and_mono (Entails.refl _) h1)
      (Entails.imp_elim (Entails.refl (Formula.imp a b)))) h2)

def Lind : HeytingAlg where
  Carrier := Quotient fSetoid
  le := Quotient.lift₂ (fun a b => Entails a b) (fun a b a' b' ha hb =>
    propext ⟨fun h => Entails.trans ha.2 (Entails.trans h hb.1),
      fun h => Entails.trans ha.1 (Entails.trans h hb.2)⟩)
  bot := Quotient.mk fSetoid Formula.bot
  top := Quotient.mk fSetoid Formula.top
  inf := Quotient.map₂ Formula.and (fun _ _ ha _ _ hb => ⟨and_mono ha.1 hb.1, and_mono ha.2 hb.2⟩)
  sup := Quotient.map₂ Formula.or (fun _ _ ha _ _ hb => ⟨or_mono ha.1 hb.1, or_mono ha.2 hb.2⟩)
  himp := Quotient.map₂ Formula.imp (fun _ _ ha _ _ hb => ⟨imp_mono ha.2 hb.1, imp_mono ha.1 hb.2⟩)
  le_refl x := Quotient.inductionOn x fun a => Entails.refl a
  le_trans {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => Entails.trans h1 h2
  le_antisymm {x y} := Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
  bot_le x := Quotient.inductionOn x fun a => Entails.bot_elim a
  le_top x := Quotient.inductionOn x fun a => Entails.top_intro a
  inf_le_left x y := Quotient.inductionOn₂ x y fun a b => Entails.and_elim_l a b
  inf_le_right x y := Quotient.inductionOn₂ x y fun a b => Entails.and_elim_r a b
  le_inf {z x y} := Quotient.inductionOn₃ z x y fun _ _ _ h1 h2 => Entails.and_intro h1 h2
  le_sup_left x y := Quotient.inductionOn₂ x y fun a b => Entails.or_intro_l a b
  le_sup_right x y := Quotient.inductionOn₂ x y fun a b => Entails.or_intro_r a b
  sup_le {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => Entails.or_elim h1 h2
  le_himp_iff {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ =>
    ⟨fun h => Entails.imp_elim h, fun h => Entails.imp_intro h⟩

lemma eval_lind (φ : Formula) :
    eval Lind (fun n => Quotient.mk fSetoid (Formula.var n)) φ = Quotient.mk fSetoid φ := by
  induction φ with
  | var n => rfl
  | bot => rfl
  | top => rfl
  | and a b iha ihb => simp only [eval, iha, ihb]; rfl
  | or a b iha ihb => simp only [eval, iha, ihb]; rfl
  | imp a b iha ihb => simp only [eval, iha, ihb]; rfl

def Three : HeytingAlg where
  Carrier := Fin 3
  le a b := a ≤ b
  bot := 0
  top := 2
  inf a b := if a ≤ b then a else b
  sup a b := if a ≤ b then b else a
  himp a b := if a ≤ b then 2 else b
  le_refl x := by revert x; decide
  le_trans {x y z} := by revert x y z; decide
  le_antisymm {x y} := by revert x y; decide
  bot_le x := by revert x; decide
  le_top x := by revert x; decide
  inf_le_left x y := by revert x y; decide
  inf_le_right x y := by revert x y; decide
  le_inf {z x y} := by revert x y z; decide
  le_sup_left x y := by revert x y; decide
  le_sup_right x y := by revert x y; decide
  sup_le {x y z} := by revert x y z; decide
  le_himp_iff {x y z} := by revert x y z; decide

end OMA.S_mo_509728

theorem OMA.solution : type_of% @OMA.S_mo_509728.main := by
  have key : ∀ φ : Formula, Provable φ ↔ ValidHeyting φ := by
    intro φ
    constructor
    · intro h H val
      exact H.le_antisymm (H.le_top _) (sound h H val)
    · intro h
      have := h Lind (fun n => Quotient.mk fSetoid (Formula.var n))
      rw [eval_lind] at this
      exact (Quotient.exact this).2
  refine ⟨key, ?_⟩
  intro h
  have := (key _).mp h Three (fun _ => (1 : Fin 3))
  exact absurd this (by show ¬ ((1 : Fin 3) = 2); decide)
