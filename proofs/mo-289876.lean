import OMAStatements.S_mo_289876
import Mathlib

namespace OMA.P_mo_289876

open OMA.S_mo_289876

theorem eval_rel {sig : Signature} {IsSmall : Type → Prop} (M : InfStructure sig IsSmall)
    {Var α : Type} (hα : IsSmall α) (r : sig.Rel α) (vars : α → Var) (env : Var → M.dom) :
    evalInf M (.rel hα r vars) env = M.interp hα r (fun a => env (vars a)) := rfl

theorem eval_eq {sig : Signature} {IsSmall : Type → Prop} (M : InfStructure sig IsSmall)
    {Var : Type} (x y : Var) (env : Var → M.dom) :
    evalInf M (.eq x y) env = (env x = env y) := rfl

theorem eval_neg {sig : Signature} {IsSmall : Type → Prop} (M : InfStructure sig IsSmall)
    {Var : Type} (φ : InfFormula sig IsSmall Var) (env : Var → M.dom) :
    evalInf M (.neg φ) env = ¬ evalInf M φ env := rfl

theorem eval_conj {sig : Signature} {IsSmall : Type → Prop} (M : InfStructure sig IsSmall)
    {Var ι : Type} (hι : IsSmall ι) (φ : ι → InfFormula sig IsSmall Var) (env : Var → M.dom) :
    evalInf M (.conj hι φ) env = ∀ i, evalInf M (φ i) env := rfl

theorem eval_ex {sig : Signature} {IsSmall : Type → Prop} (M : InfStructure sig IsSmall)
    {Var ι : Type} (hι : IsSmall ι) (φ : InfFormula sig IsSmall (ι ⊕ Var)) (env : Var → M.dom) :
    evalInf M (.ex hι φ) env = ∃ vals : ι → M.dom, evalInf M φ (Sum.elim vals env) := rfl

variable {I : Type} {IsSmall : Type → Prop}

theorem U_and (hBool : IsSmall Bool) (U : SmallCompleteUltrafilter I IsSmall) {P Q : I → Prop}
    (hP : U.U P) (hQ : U.U Q) : U.U (fun i => P i ∧ Q i) := by
  have h := U.inter_small hBool (fun b i => if b then P i else Q i)
    (fun b => by cases b <;> simpa)
  exact U.upward (fun i hi => ⟨by simpa using hi true, by simpa using hi false⟩) h

theorem U_not (hBool : IsSmall Bool) (U : SmallCompleteUltrafilter I IsSmall) (P : I → Prop) :
    (¬ U.U P) ↔ U.U (fun i => ¬ P i) := by
  constructor
  · intro h
    rcases U.ultra P with h' | h'
    · exact absurd h' h
    · exact h'
  · intro h hP
    exact U.empty (U.upward (fun i hi => hi.2 hi.1) (U_and hBool U hP h))

theorem U_const (U : SmallCompleteUltrafilter I IsSmall) (p : Prop) :
    U.U (fun _ => p) ↔ p := by
  constructor
  · intro h
    by_contra hp
    exact U.empty (U.upward (fun _ hi => hp hi) h)
  · intro hp
    exact U.upward (fun _ _ => hp) U.univ

theorem los {sig : Signature} (hBool : IsSmall Bool) (A : InfStructure sig IsSmall)
    (U : SmallCompleteUltrafilter I IsSmall) :
    ∀ {Var : Type} (φ : InfFormula sig IsSmall Var) (env : Var → I → A.dom),
      evalInf (ultStructure hBool A U) φ
          (fun v => Quotient.mk (ultSetoid I A.dom hBool U) (env v)) ↔
        U.U (fun i => evalInf A φ (fun v => env v i)) := by
  intro Var φ
  induction φ with
  | rel hα r vars =>
    intro env
    simp only [eval_rel]
    constructor
    · rintro ⟨f, hf, hU⟩
      have h1 : ∀ a, U.U (fun i => f a i = env (vars a) i) := fun a => Quotient.exact (hf a)
      have h2 := U.inter_small hα _ h1
      refine U.upward (fun i hi => ?_) (U_and hBool U h2 hU)
      have e : (fun a => env (vars a) i) = (fun a => f a i) := funext fun a => (hi.1 a).symm
      rw [e]; exact hi.2
    · intro h
      exact ⟨fun a => env (vars a), fun a => rfl, h⟩
  | eq x y =>
    intro env
    simp only [eval_eq]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  | neg φ ih =>
    intro env
    simp only [eval_neg]
    exact (not_congr (ih env)).trans (U_not hBool U _)
  | conj hι φ ih =>
    intro env
    simp only [eval_conj]
    constructor
    · intro h
      exact U.inter_small hι _ (fun a => (ih a env).1 (h a))
    · intro h a
      exact (ih a env).2 (U.upward (fun i hi => hi a) h)
  | ex hι φ ih =>
    intro env
    simp only [eval_ex]
    constructor
    · rintro ⟨vals, h⟩
      have hrep : ∀ a, ∃ g : I → A.dom,
          Quotient.mk (ultSetoid I A.dom hBool U) g = vals a :=
        fun a => Quotient.exists_rep (vals a)
      choose g hg using hrep
      have e : Sum.elim vals (fun v => Quotient.mk (ultSetoid I A.dom hBool U) (env v)) =
          fun v => Quotient.mk (ultSetoid I A.dom hBool U) (Sum.elim g env v) := by
        funext v
        cases v with
        | inl a => exact (hg a).symm
        | inr v => rfl
      have h3 := (ih (Sum.elim g env)).1 ((congrArg (evalInf (ultStructure hBool A U) φ) e).mp h)
      refine U.upward (fun i hi => ⟨fun a => g a i, ?_⟩) h3
      have e2 : Sum.elim (fun a => g a i) (fun v => env v i) =
          fun v => Sum.elim g env v i := by
        funext v
        cases v <;> rfl
      rw [e2]; exact hi
    · intro h
      have hex : ∃ i0, ∃ vals : _ → A.dom, evalInf A φ (Sum.elim vals (fun v => env v i0)) := by
        by_contra hne
        exact U.empty (U.upward (fun i hi => hne ⟨i, hi⟩) h)
      obtain ⟨i0, vals0, -⟩ := hex
      classical
      let g : _ → I → A.dom := fun a i =>
        if hi : (∃ vals : _ → A.dom, evalInf A φ (Sum.elim vals (fun v => env v i)))
        then Classical.choose hi a else vals0 a
      have hgU : U.U (fun i => evalInf A φ (fun v => Sum.elim g env v i)) := by
        refine U.upward (fun i hi => ?_) h
        have e : (fun v => Sum.elim g env v i) =
            Sum.elim (Classical.choose hi) (fun v => env v i) := by
          funext v
          cases v with
          | inl a =>
            show g a i = _
            simp only [g]
            rw [dif_pos hi]
            rfl
          | inr v => rfl
        rw [e]; exact Classical.choose_spec hi
      have h4 := (ih (Sum.elim g env)).2 hgU
      refine ⟨fun a => Quotient.mk (ultSetoid I A.dom hBool U) (g a), ?_⟩
      have e3 : Sum.elim (fun a => Quotient.mk (ultSetoid I A.dom hBool U) (g a))
          (fun v => Quotient.mk (ultSetoid I A.dom hBool U) (env v)) =
          fun v => Quotient.mk (ultSetoid I A.dom hBool U) (Sum.elim g env v) := by
        funext v
        cases v <;> rfl
      exact (congrArg (evalInf (ultStructure hBool A U) φ) e3).mpr h4

end OMA.P_mo_289876

open OMA.S_mo_289876 OMA.P_mo_289876 in
/-- Los's theorem by induction on infinitary formulas using small-completeness of the ultrafilter; the diagonal case reduces to constant predicates; the bounded-predecessor formula is evaluated directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_289876.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro sig I IsSmall hBool A U Var φ env
    exact los hBool A U φ env
  · intro sig I IsSmall hBool A U Var φ env
    exact (los hBool A U φ (fun v _ => env v)).trans (U_const U _)
  · intro A B IsSmallPlus hUnit hBool ltA ltB j κ hκ hc
    obtain ⟨c, hc, hne⟩ := hc
    constructor
    · unfold boundedPredFormula
      rw [eval_neg, eval_ex]
      rintro ⟨vals, h⟩
      rw [eval_conj] at h
      have ht : ltA (vals ()) κ := h true
      have hf : ∀ a : {a : A // ltA a κ}, ¬ (vals () = a.1) := h false
      exact hf ⟨_, ht⟩ rfl
    · unfold boundedPredFormula
      rw [eval_neg, eval_ex]
      intro hB
      refine hB ⟨fun _ => c, ?_⟩
      rw [eval_conj]
      intro b
      cases b with
      | true =>
        show ltB c (j κ)
        exact hc
      | false =>
        show ∀ a : {a : A // ltA a κ}, ¬ (c = j a.1)
        exact fun a => hne a.1 a.2
