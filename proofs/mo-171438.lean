import OMAStatements.S_mo_171438
import Mathlib
open OMA.S_mo_171438 in
/-- All round trips hold by definitional unfolding; Nat-flows are determined by act 1 via induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_171438.main := by
  refine ⟨fun M C => ⟨fun X => rfl, fun F => rfl, fun X => rfl, fun φ ψ => rfl, fun φ => rfl,
    fun α => HEq.rfl⟩, fun A step => ⟨rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · intro X hX h1
    obtain ⟨obj, act, act_one, act_mul⟩ := X
    subst hX
    have h1' : act (1 : Nat) = step := eq_of_heq h1
    have key : act = (iterFlow obj step).act := by
      funext n
      induction n with
      | zero => exact act_one
      | succ n ih =>
        funext x
        have := congrFun (act_mul n (1 : Nat)) x
        change act (n + 1) x = step ((iterFlow obj step).act n x)
        rw [← ih, ← h1']
        exact this
    have gen : ∀ a h1 h2, a = (iterFlow obj step).act →
        (MonoidFlow.mk (M := natAddMonoid) (C := setCat) obj a h1 h2) = iterFlow obj step := by
      rintro a h1 h2 rfl; rfl
    exact gen act act_one act_mul key
  · have hn : ∀ (n : Nat) (x : Bool), boolNotFlow.act n (!x) = !(boolNotFlow.act n x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; change (!(boolNotFlow.act n (!x))) = !(!(boolNotFlow.act n x)); rw [ih]
    exact ⟨⟨not, fun g => by funext x; exact (hn g x).symm⟩, rfl⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨hom, eqv⟩ := φ
    subst hφ
    have := congrFun (eqv (1 : Nat)) true
    exact Bool.false_ne_true (this : false = true)
