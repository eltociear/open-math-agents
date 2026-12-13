import OMAStatements.S_mo_290014
import Mathlib.Tactic

namespace OMA.P_mo_290014

open OMA.S_mo_290014

theorem uniq (x y : List Bool) (b b' : Bool) (hx : 1 ≤ x.length) (hy : 1 ≤ y.length)
    (h : List.replicate (x.length ^ 3) b ++ x = List.replicate (y.length ^ 3) b' ++ y) :
    b = b' ∧ x = y := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at hl
  have hxy : x.length = y.length := by
    rcases Nat.lt_trichotomy x.length y.length with h1 | h1 | h1
    · have := Nat.pow_lt_pow_left h1 (show 3 ≠ 0 by decide)
      omega
    · exact h1
    · have := Nat.pow_lt_pow_left h1 (show 3 ≠ 0 by decide)
      omega
  rw [hxy] at h
  have h2 := List.append_inj h (by simp)
  refine ⟨?_, h2.2⟩
  obtain ⟨m, hm⟩ : ∃ m, y.length ^ 3 = m + 1 :=
    ⟨y.length ^ 3 - 1, by have : 0 < y.length ^ 3 := Nat.pow_pos hy; omega⟩
  have h3 := h2.1
  rw [hm, List.replicate_succ, List.replicate_succ] at h3
  exact (List.cons.inj h3).1

theorem f_false (g : List Bool → Bool) (x : List Bool) (hx : 1 ≤ x.length) :
    milovanovF g (List.replicate (x.length ^ 3) false ++ x) =
      (if g x then [true, true] else [false, false]) ++ x := by
  have h0 : IsCubicPad false (List.replicate (x.length ^ 3) false ++ x) := ⟨x, hx, rfl⟩
  have hc := Classical.choose_spec h0
  have e : Classical.choose h0 = x := (uniq _ _ _ _ hx hc.1 hc.2).2.symm
  unfold milovanovF
  rw [dif_pos h0]
  dsimp only
  rw [e]

theorem f_true (g : List Bool → Bool) (x : List Bool) (hx : 1 ≤ x.length) :
    milovanovF g (List.replicate (x.length ^ 3) true ++ x) =
      (if g x then [false, false] else [true, true]) ++ x := by
  have h1 : IsCubicPad true (List.replicate (x.length ^ 3) true ++ x) := ⟨x, hx, rfl⟩
  have h0 : ¬ IsCubicPad false (List.replicate (x.length ^ 3) true ++ x) := by
    rintro ⟨y, hy, h⟩
    have h2 := (uniq x y true false hx hy h).1
    cases h2
  have hc := Classical.choose_spec h1
  have e : Classical.choose h1 = x := (uniq _ _ _ _ hx hc.1 hc.2).2.symm
  unfold milovanovF
  rw [dif_neg h0, dif_pos h1]
  dsimp only
  rw [e]

theorem f_else (g : List Bool → Bool) (z : List Bool) (h0 : ¬ IsCubicPad false z)
    (h1 : ¬ IsCubicPad true z) : milovanovF g z = [false, true] ++ z := by
  unfold milovanovF
  rw [dif_neg h0, dif_neg h1]

theorem cases3 (z : List Bool) :
    (∃ x : List Bool, 1 ≤ x.length ∧ z = List.replicate (x.length ^ 3) false ++ x) ∨
    (∃ x : List Bool, 1 ≤ x.length ∧ z = List.replicate (x.length ^ 3) true ++ x) ∨
    (¬ IsCubicPad false z ∧ ¬ IsCubicPad true z) := by
  by_cases h0 : IsCubicPad false z
  · exact Or.inl h0
  · by_cases h1 : IsCubicPad true z
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

/-- Explicit left inverse of `milovanovF g`. -/
def dec (g : List Bool → Bool) : List Bool → List Bool
  | true :: true :: x => List.replicate (x.length ^ 3) (!g x) ++ x
  | false :: false :: x => List.replicate (x.length ^ 3) (g x) ++ x
  | false :: true :: z => z
  | _ => []

theorem dec_f (g : List Bool → Bool) (z : List Bool) : dec g (milovanovF g z) = z := by
  rcases cases3 z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨h0, h1⟩
  · rw [f_false g x hx]
    cases hg : g x <;> simp [dec, hg]
  · rw [f_true g x hx]
    cases hg : g x <;> simp [dec, hg]
  · rw [f_else g z h0 h1]
    simp [dec]

theorem honest (g : List Bool → Bool) (z : List Bool) :
    z.length ≤ (milovanovF g z).length ^ 3 + (milovanovF g z).length := by
  rcases cases3 z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨h0, h1⟩
  · have hl : (milovanovF g (List.replicate (x.length ^ 3) false ++ x)).length = x.length + 2 := by
      rw [f_false g x hx]
      cases g x <;> simp
    rw [hl]
    have := Nat.pow_le_pow_left (show x.length ≤ x.length + 2 by omega) 3
    simp only [List.length_append, List.length_replicate]
    omega
  · have hl : (milovanovF g (List.replicate (x.length ^ 3) true ++ x)).length = x.length + 2 := by
      rw [f_true g x hx]
      cases g x <;> simp
    rw [hl]
    have := Nat.pow_le_pow_left (show x.length ≤ x.length + 2 by omega) 3
    simp only [List.length_append, List.length_replicate]
    omega
  · have hl : (milovanovF g z).length = z.length + 2 := by
      rw [f_else g z h0 h1]
      simp
    rw [hl]
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_left _ _)

end OMA.P_mo_290014

/-- Padded inputs have a unique pad decomposition, so the function has explicit closed forms and an explicit left inverse; honesty and the inversion clause follow by case analysis. -/
theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  refine ⟨Function.LeftInverse.injective (OMA.P_mo_290014.dec_f g), OMA.P_mo_290014.honest g, ?_⟩
  intro x hx
  have hz : OMA.S_mo_290014.milovanovF g (List.replicate (x.length ^ 3) (!g x) ++ x) =
      [true, true] ++ x := by
    cases hg : g x
    · rw [Bool.not_false, OMA.P_mo_290014.f_true g x hx, hg]
      simp
    · rw [Bool.not_true, OMA.P_mo_290014.f_false g x hx, hg]
      simp
  refine ⟨List.replicate (x.length ^ 3) (!g x) ++ x, ⟨hz, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, x.length ^ 3 = m + 1 :=
      ⟨x.length ^ 3 - 1, by have : 0 < x.length ^ 3 := Nat.pow_pos hx; omega⟩
    rw [hm, List.replicate_succ]
    simp
  · intro z' hz'
    have h := OMA.P_mo_290014.dec_f g z'
    rw [hz'] at h
    rw [← h]
    simp [OMA.P_mo_290014.dec]
