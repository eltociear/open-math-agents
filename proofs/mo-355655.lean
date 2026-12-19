import OMAStatements.S_mo_355655
import Mathlib
namespace OMA.P_mo_355655
open OMA.S_mo_355655
theorem avoid (K : Type) (hK : ∀ seq : Nat → Nat → K, ∃ a : K, ∀ i j, a ≠ seq i j) :
    ∀ (n : Nat) (V : Nat → Coeff K n → Prop),
      (∀ i, thin n (V i)) → (∀ i, ∃ x, ¬V i x) → ∃ x, ∀ i, ¬V i x := by
  intro n
  induction n with
  | zero =>
    intro V _ hex
    refine ⟨(), fun i => ?_⟩
    obtain ⟨x, hx⟩ := hex i
    exact hx
  | succ n ih =>
    intro V hthin hex
    have h1 : ∀ i t, thin n (fun x => V i (t, x)) := fun i => (hthin i).1
    have h2 : ∀ i (x : Coeff K n), (∃ t : K, ¬V i (t, x)) →
        ∃ roots : Nat → K, ∀ t : K, V i (t, x) → ∃ j, t = roots j := fun i => (hthin i).2
    choose x0 hx0 using hex
    have hr : ∀ i, ∃ roots : Nat → K, ∀ t : K, V i (t, (x0 i).2) → ∃ j, t = roots j :=
      fun i => h2 i (x0 i).2 ⟨(x0 i).1, hx0 i⟩
    choose roots hroots using hr
    obtain ⟨t, ht⟩ := hK roots
    have hne : ∀ i, ∃ y, ¬V i (t, y) := by
      intro i
      refine ⟨(x0 i).2, fun hv => ?_⟩
      obtain ⟨j, hj⟩ := hroots i t hv
      exact ht i j hj
    obtain ⟨y, hy⟩ := ih (fun i y => V i (t, y)) (fun i => h1 i t) hne
    exact ⟨(t, y), hy⟩
end OMA.P_mo_355655
/-- Induction on the number of coefficients: the root sequences at a non-vanishing witness of each V i enumerate the bad first coordinates, so the field hypothesis gives a good first coordinate t, and the slices at t are thin; the second part uses two distinct field elements. -/
theorem OMA.solution : type_of% @OMA.S_mo_355655.main := by
  intro K hK
  refine ⟨OMA.P_mo_355655.avoid K hK, fun n S => ⟨S.1, rfl, ?_⟩⟩
  obtain ⟨b, hb⟩ := hK (fun _ _ => S.1)
  exact ⟨(b, S.2), hb 0 0⟩
