import OMAStatements.S_mo_413523
import Mathlib

namespace OMA.Pre413523
open OMA.S_mo_413523

variable {n : ℕ}

def c (i j : Fin (n + 1)) (m : Fin (j.val - i.val - 1)) : Fin (n + 1) :=
  ⟨i.val + 1 + m.val, by have := m.isLt; have := j.isLt; omega⟩

theorem c_val (i j : Fin (n + 1)) (m : Fin (j.val - i.val - 1)) :
    (c i j m).val = i.val + 1 + m.val := rfl

def inv (i j : Fin (n + 1)) (f : Fin (j.val - i.val - 1) → Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun k => k = i ∨ k = j ∨ ∃ m, c i j m = k ∧ f m = true)

theorem mem_inv (i j : Fin (n + 1)) (f : Fin (j.val - i.val - 1) → Bool) (k : Fin (n + 1)) :
    k ∈ inv i j f ↔ k = i ∨ k = j ∨ ∃ m, c i j m = k ∧ f m = true := by
  simp [inv]

theorem cases_mem (i j k : Fin (n + 1)) (h1 : i ≤ k) (h2 : k ≤ j) :
    k = i ∨ k = j ∨ ∃ m, c i j m = k := by
  by_cases hi : k = i
  · exact Or.inl hi
  by_cases hj : k = j
  · exact Or.inr (Or.inl hj)
  right; right
  have h1' : i.val ≤ k.val := h1
  have h2' : k.val ≤ j.val := h2
  have hi' : k.val ≠ i.val := fun h => hi (Fin.ext h)
  have hj' : k.val ≠ j.val := fun h => hj (Fin.ext h)
  refine ⟨⟨k.val - i.val - 1, by omega⟩, Fin.ext ?_⟩
  rw [c_val]
  simp only
  omega

theorem c_mem_inv (i j : Fin (n + 1)) (f : Fin (j.val - i.val - 1) → Bool)
    (m : Fin (j.val - i.val - 1)) : c i j m ∈ inv i j f ↔ f m = true := by
  rw [mem_inv]
  constructor
  · rintro (h | h | ⟨m', hm', hf⟩)
    · have := congrArg Fin.val h
      rw [c_val] at this
      omega
    · have := congrArg Fin.val h
      rw [c_val] at this
      have := m.isLt
      omega
    · have := congrArg Fin.val hm'
      rw [c_val, c_val] at this
      have hmm : m' = m := Fin.ext (by omega)
      rw [← hmm]; exact hf
  · intro hf
    exact Or.inr (Or.inr ⟨m, rfl, hf⟩)

end OMA.Pre413523

open OMA.S_mo_413523 OMA.Pre413523 in
theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  refine ⟨{ toFun := fun I m => decide (c i j m ∈ I.1)
            invFun := fun f => ⟨inv i j f, (mem_inv i j f i).mpr (Or.inl rfl),
              (mem_inv i j f j).mpr (Or.inr (Or.inl rfl)), ?_⟩
            left_inv := ?_
            right_inv := ?_
            map_rel_iff' := ?_ }⟩
  · intro k hk
    rw [mem_inv] at hk
    rcases hk with rfl | rfl | ⟨m, rfl, -⟩
    · exact ⟨le_rfl, hij⟩
    · exact ⟨hij, le_rfl⟩
    · have := m.isLt
      constructor
      · rw [Fin.le_def, c_val]; omega
      · rw [Fin.le_def, c_val]; omega
  · rintro ⟨I, hi, hj, hI⟩
    apply Subtype.ext
    ext k
    simp only [mem_inv]
    constructor
    · rintro (rfl | rfl | ⟨m, rfl, hm⟩)
      · exact hi
      · exact hj
      · exact of_decide_eq_true hm
    · intro hk
      rcases cases_mem i j k (hI k hk).1 (hI k hk).2 with h | h | ⟨m, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨m, rfl, decide_eq_true hk⟩)
  · intro f
    funext m
    have key := c_mem_inv i j f m
    by_cases hf : f m = true
    · rw [hf]; exact decide_eq_true (key.mpr hf)
    · rw [Bool.not_eq_true] at hf
      rw [hf]
      exact decide_eq_false (fun hp => by
        have h := key.mp hp
        rw [hf] at h
        exact Bool.false_ne_true h)
  · intro I I'
    constructor
    · intro h
      change I.1 ⊆ I'.1
      intro k hk
      rcases cases_mem i j k (I.2.2.2 k hk).1 (I.2.2.2 k hk).2 with rfl | rfl | ⟨m, rfl⟩
      · exact I'.2.1
      · exact I'.2.2.1
      · exact of_decide_eq_true (Bool.le_iff_imp.mp (h m) (decide_eq_true hk))
    · intro h m
      apply Bool.le_iff_imp.mpr
      intro hm
      exact decide_eq_true (h (of_decide_eq_true hm))
