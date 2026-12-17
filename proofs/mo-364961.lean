import OMAStatements.S_mo_364961
import Mathlib

namespace OMA.P_mo_364961
open OMA.S_mo_364961

structure Hil (F : Type) where
  imp : F → F → F
  P : F → Prop
  K : ∀ A B, P (imp A (imp B A))
  S : ∀ A B C, P (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  mp : ∀ {A B}, P (imp A B) → P A → P B

variable {F : Type} (H : Hil F)

inductive Der : List F → F → Prop
  | hyp {Γ : List F} {A : F} : A ∈ Γ → Der Γ A
  | thm {Γ : List F} {A : F} : H.P A → Der Γ A
  | mp {Γ : List F} {A B : F} : Der Γ (H.imp A B) → Der Γ A → Der Γ B

theorem hI (A : F) : H.P (H.imp A A) :=
  H.mp (H.mp (H.S A (H.imp A A) A) (H.K A (H.imp A A))) (H.K A A)

theorem deduct {Γ : List F} {A B : F} (h : Der H (A :: Γ) B) : Der H Γ (H.imp A B) := by
  induction h with
  | hyp hm =>
    rcases List.mem_cons.mp hm with e | e
    · subst e; exact Der.thm (hI H _)
    · exact Der.mp (Der.thm (H.K _ _)) (Der.hyp e)
  | thm hp => exact Der.mp (Der.thm (H.K _ _)) (Der.thm hp)
  | mp _ _ ih1 ih2 => exact Der.mp (Der.mp (Der.thm (H.S _ _ _)) ih1) ih2

theorem closed' {Γ : List F} {A : F} (h : Der H Γ A) : Γ = [] → H.P A := by
  induction h with
  | hyp hm => intro e; subst e; simp at hm
  | thm hp => intro _; exact hp
  | mp _ _ ih1 ih2 => intro e; exact H.mp (ih1 e) (ih2 e)

theorem closed {A : F} (h : Der H [] A) : H.P A := closed' H h rfl

end OMA.P_mo_364961

namespace OMA.P_mo_364961
open OMA.S_mo_364961

def GH : Hil ModalFormula where
  imp := .imp
  P := GLProv
  K := GLProv.axK
  S := GLProv.axS
  mp := GLProv.mp

def SH (S : ProvabilityStructure) : Hil S.Form where
  imp := S.imp
  P := S.Prv
  K := S.axK
  S := S.axS
  mp := S.mp

theorem gl_boxlift {A B : ModalFormula} (h : GLProv (.imp A B)) :
    GLProv (.imp (.box A) (.box B)) :=
  GLProv.mp (GLProv.axDist A B) (GLProv.nec h)

def conj (A Y : ModalFormula) : ModalFormula := .imp (.imp A (.imp Y .bot)) .bot

theorem conj_l (A Y : ModalFormula) : GLProv (.imp (conj A Y) A) := by
  apply closed GH
  apply deduct GH
  refine Der.mp (Der.thm (GLProv.axDN A)) (deduct GH ?_)
  refine Der.mp (Der.hyp (A := conj A Y) (by simp)) (deduct GH (deduct GH ?_))
  exact Der.mp (Der.hyp (A := ModalFormula.imp A .bot) (by simp)) (Der.hyp (by simp))

theorem conj_r (A Y : ModalFormula) : GLProv (.imp (conj A Y) Y) := by
  apply closed GH
  apply deduct GH
  refine Der.mp (Der.thm (GLProv.axDN Y)) (deduct GH ?_)
  refine Der.mp (Der.hyp (A := conj A Y) (by simp)) (deduct GH (deduct GH ?_))
  exact Der.mp (Der.hyp (A := ModalFormula.imp Y .bot) (by simp)) (Der.hyp (by simp))

theorem conj_i (A Y : ModalFormula) : GLProv (.imp A (.imp Y (conj A Y))) := by
  apply closed GH
  apply deduct GH; apply deduct GH; apply deduct GH
  exact Der.mp (Der.mp (Der.hyp (A := ModalFormula.imp A (.imp Y .bot)) (by simp)) (Der.hyp (by simp)))
    (Der.hyp (by simp))

theorem gl_four (A : ModalFormula) : GLProv (.imp (.box A) (.box (.box A))) := by
  let C := conj A (.box A)
  have bC : GLProv (.imp (.box C) (.box A)) := gl_boxlift (conj_l _ _)
  have t : GLProv (.imp A (.imp (.box C) C)) := by
    apply closed GH; apply deduct GH; apply deduct GH
    exact Der.mp (Der.mp (Der.thm (conj_i A (.box A))) (Der.hyp (A := A) (by simp)))
      (Der.mp (Der.thm bC) (Der.hyp (A := ModalFormula.box C) (by simp)))
  have t2 := gl_boxlift t
  have t3 : GLProv (.imp (.box A) (.box C)) := by
    apply closed GH; apply deduct GH
    exact Der.mp (Der.thm (GLProv.axLob C)) (Der.mp (Der.thm t2) (Der.hyp (by simp)))
  have t4 : GLProv (.imp (.box C) (.box (.box A))) := gl_boxlift (conj_r _ _)
  apply closed GH; apply deduct GH
  exact Der.mp (Der.thm t4) (Der.mp (Der.thm t3) (Der.hyp (by simp)))

theorem gl_lobrule (A : ModalFormula) (h : GLProv (.imp (.box A) A)) : GLProv A :=
  GLProv.mp h (GLProv.mp (GLProv.axLob A) (GLProv.nec h))

theorem gl_godel : GLProv (.imp (mNeg (.box .bot)) (mNeg (.box (mNeg (.box .bot))))) := by
  apply closed GH; apply deduct GH; apply deduct GH
  exact Der.mp (Der.hyp (A := mNeg (.box .bot)) (by simp))
    (Der.mp (Der.thm (GLProv.axLob .bot)) (Der.hyp (by simp [mNeg])))

/-! Arithmetical soundness -/

theorem s_boxlift (S : ProvabilityStructure) {A B : S.Form} (h : S.Prv (S.imp A B)) :
    S.Prv (S.imp (S.box A) (S.box B)) :=
  S.mp (S.hbl2 A B) (S.hbl1 h)

theorem s_lob (S : ProvabilityStructure) (A : S.Form) :
    S.Prv (S.imp (S.box (S.imp (S.box A) A)) (S.box A)) := by
  obtain ⟨D, d1, d2⟩ := S.diag A
  have e1 := s_boxlift S d1
  have e2 : S.Prv (S.imp (S.box D) (S.box A)) := by
    apply closed (SH S); apply deduct (SH S)
    exact Der.mp (Der.mp (Der.thm (S.hbl2 (S.box D) A)) (Der.mp (Der.thm e1)
      (Der.hyp (A := S.box D) (by simp))))
      (Der.mp (Der.thm (S.hbl3 D)) (Der.hyp (A := S.box D) (by simp)))
  have e3a : S.Prv (S.imp (S.imp (S.box A) A) (S.imp (S.box D) A)) := by
    apply closed (SH S); apply deduct (SH S); apply deduct (SH S)
    exact Der.mp (Der.hyp (A := S.imp (S.box A) A) (by simp))
      (Der.mp (Der.thm e2) (Der.hyp (A := S.box D) (by simp)))
  have e3b := s_boxlift S e3a
  have e3c := s_boxlift S d2
  apply closed (SH S); apply deduct (SH S)
  exact Der.mp (Der.thm e2) (Der.mp (Der.thm e3c) (Der.mp (Der.thm e3b)
    (Der.hyp (by simp))))

theorem arith (S : ProvabilityStructure) (val : Nat → S.Form) (φ : ModalFormula)
    (h : GLProv φ) : S.Prv (realize S val φ) := by
  induction h with
  | axK A B => exact S.axK _ _
  | axS A B C => exact S.axS _ _ _
  | axDN A => exact S.axDN _
  | axDist A B => exact S.hbl2 _ _
  | axLob A => exact s_lob S _
  | mp _ _ ih1 ih2 => exact S.mp ih1 ih2
  | nec _ ih => exact S.hbl1 ih

/-! Kripke semantics -/

theorem allFin_iff (n : Nat) (p : Fin n → Bool) : allFin n p = true ↔ ∀ i, p i = true := by
  induction n with
  | zero => simp [allFin]
  | succ n ih =>
    rw [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact h2 j
      · exact h1
    · intro h
      exact ⟨h _, fun i => h _⟩

theorem ev_box (n : Nat) (R : Fin n → Fin n → Bool) (V : Nat → Fin n → Bool) (w : Fin n)
    (A : ModalFormula) : evalModal n R V w (.box A) = true ↔
      ∀ u, R w u = true → evalModal n R V u A = true := by
  rw [evalModal, allFin_iff]
  apply forall_congr'
  intro u
  cases R w u <;> simp

theorem ev_imp (n : Nat) (R : Fin n → Fin n → Bool) (V : Nat → Fin n → Bool) (w : Fin n)
    (A B : ModalFormula) : evalModal n R V w (.imp A B) = true ↔
      (evalModal n R V w A = true → evalModal n R V w B = true) := by
  rw [evalModal]
  cases evalModal n R V w A <;> simp

theorem kripke (n : Nat) (R : Fin n → Fin n → Bool) (hirr : ∀ i : Fin n, R i i = false)
    (htr : ∀ i j k : Fin n, R i j = true → R j k = true → R i k = true)
    (V : Nat → Fin n → Bool) (φ : ModalFormula) (h : GLProv φ) :
    ∀ w : Fin n, evalModal n R V w φ = true := by
  induction h with
  | axK A B => intro w; simp only [ev_imp]; intro a _; exact a
  | axS A B C => intro w; simp only [ev_imp]; intro f g a; exact f a (g a)
  | axDN A =>
    intro w; simp only [ev_imp]; intro h
    by_contra hc
    have : evalModal n R V w .bot = true := h (fun ha => absurd ha hc)
    simp [evalModal] at this
  | axDist A B =>
    intro w; simp only [ev_imp, ev_box]
    intro f g u hu; exact f u hu (g u hu)
  | axLob A =>
    intro w; simp only [ev_imp, ev_box]
    intro hyp
    let sc : Fin n → Nat := fun u => (Finset.univ.filter (fun v => R u v = true)).card
    have key : ∀ m u, sc u = m → R w u = true → evalModal n R V u A = true := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro u hm hwu
        have hu := hyp u hwu
        apply hu
        intro v huv
        refine ih (sc v) ?_ v rfl (htr _ _ _ hwu huv)
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨v, by simp [huv], by simp [hirr v]⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact htr _ _ _ huv hx
    exact fun u hu => key _ u rfl hu
  | mp _ _ ih1 ih2 => intro w; exact (ev_imp _ _ _ _ _ _).mp (ih1 w) (ih2 w)
  | nec _ ih => intro w; rw [ev_box]; intro u _; exact ih u

theorem frame_conv (n : Nat) (R : Fin n → Fin n → Bool)
    (hv : ∀ (V : Nat → Fin n → Bool) (w : Fin n),
      evalModal n R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) = true) :
    (∀ i : Fin n, R i i = false) ∧
    (¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true) := by
  classical
  constructor
  · intro i
    by_contra hii
    have hii' : R i i = true := by simpa using hii
    have := hv (fun _ u => decide (u ≠ i)) i
    simp only [ev_imp, ev_box] at this
    have h2 := this (by
      intro u _ hb
      by_cases hu : u = i
      · subst hu
        have := hb u hii'
        simp [evalModal] at this
      · simp [evalModal, hu]) i hii'
    simp [evalModal] at h2
  · rintro ⟨f, hf⟩
    have := hv (fun _ u => decide (¬ ∃ t, f t = u)) (f 0)
    simp only [ev_imp, ev_box] at this
    have h2 := this (by
      intro u _ hb
      by_cases hu : ∃ t, f t = u
      · obtain ⟨t, rfl⟩ := hu
        have := hb (f (t + 1)) (hf t)
        simp [evalModal] at this
      · simp [evalModal, hu]) (f 1) (hf 0)
    simp [evalModal] at h2

/-! Non-collapse -/

theorem chain_false (k : Nat) (V : Nat → Fin (k + 1) → Bool) :
    ∀ m (w : Fin (k + 1)), w.val + m ≤ k →
      evalModal (k + 1) (fun i j => decide (i < j)) V w (iterBox m .bot) = false := by
  intro m
  induction m with
  | zero => intro w _; simp [iterBox, evalModal]
  | succ m ih =>
    intro w hw
    have hb : ¬ (evalModal (k + 1) (fun i j => decide (i < j)) V w
        (.box (iterBox m .bot)) = true) := by
      rw [ev_box]
      intro h
      have := h ⟨w.val + 1, by omega⟩ (by simp [Fin.lt_def])
      rw [ih ⟨w.val + 1, by omega⟩ (by simp; omega)] at this
      exact Bool.false_ne_true this
    simpa [iterBox] using hb

theorem no_iter (k : Nat) : ¬ GLProv (iterBox k .bot) := by
  intro h
  have := kripke (k + 1) (fun i j => decide (i < j)) (by simp)
    (by intro i j l h1 h2; simp at h1 h2 ⊢; exact lt_trans h1 h2)
    (fun _ _ => false) _ h 0
  rw [chain_false k _ k 0 (by simp)] at this
  exact Bool.false_ne_true this

def chainS : ProvabilityStructure where
  Form := Nat → Prop
  bot := fun _ => False
  imp A B := fun n => A n → B n
  box A := fun n => ∀ m, m < n → A m
  Prv A := ∀ n, A n
  axK A B := fun _ a _ => a
  axS A B C := fun _ f g a => f a (g a)
  axDN A := fun _ h => by_contra fun hn => h hn
  mp h1 h2 := fun n => h1 n (h2 n)
  hbl1 h := fun _ m _ => h m
  hbl2 A B := fun _ f g m hm => f m hm (g m hm)
  hbl3 A := fun _ h m hm j hj => h j (lt_trans hj hm)
  diag A := by
    refine ⟨fun n => (∀ m, m < n → A m) → A n, ?_, ?_⟩
    · intro n hD hbD
      apply hD
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        exact hbD m hm (fun j hj => ih j hj (lt_trans hj hm))
    · intro n h hb
      apply h
      intro m hm _
      exact hb m hm

theorem chainS_iter (k : Nat) : ∀ n, iterBoxS chainS k chainS.bot n → n < k := by
  induction k with
  | zero => intro n h; exact absurd h (by simp [iterBoxS, chainS])
  | succ k ih =>
    intro n h
    by_contra hn
    have := ih k (h k (by omega))
    omega

end OMA.P_mo_364961

open OMA.S_mo_364961 OMA.P_mo_364961 in
/-- Hilbert derivations via a deduction theorem (4 via the conjunction A ∧ □A and Löb),
finite-frame soundness by induction on successor counts, Löb from HBL + diagonal lemma,
chain countermodels, and the well-founded ℕ-chain provability structure. -/
theorem OMA.solution : type_of% @OMA.S_mo_364961.main := by
  refine ⟨⟨gl_four, gl_lobrule, gl_godel⟩, ⟨kripke, frame_conv⟩, arith, no_iter, ?_⟩
  exact ⟨chainS, fun k h => absurd (chainS_iter k k (h k)) (lt_irrefl k)⟩
