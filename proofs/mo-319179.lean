import OMAStatements.S_mo_319179
import Mathlib

/-- Choose a witness function c and iterate countably many times the step S ↦ S ∪ c(S × S) starting from A; the union of the stages is countable and closed. -/
theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R hR A hA
  choose c hc using hR
  let B : ℕ → Set X := fun n => Nat.rec A (fun _ S => S ∪ Set.image2 c S S) n
  have hB : ∀ n, (B n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union (ih.image2 ih c)
  have hmono : ∀ m n, m ≤ n → B m ⊆ B n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact subset_rfl
    | succ n hn ih => exact ih.trans Set.subset_union_left
  refine ⟨⋃ n, B n, Set.countable_iUnion hB, Set.subset_iUnion B 0, ?_⟩
  intro x hx x' hx'
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
  exact ⟨c x x', Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr ⟨x, hmono _ _ (le_max_left _ _) hm,
    x', hmono _ _ (le_max_right _ _) hn, rfl⟩⟩, hc x x'⟩
