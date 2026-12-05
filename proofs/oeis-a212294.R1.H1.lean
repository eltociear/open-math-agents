import OMAReductions.R_oeis_a212294_R1
import Mathlib

open OMA.S_oeis_a212294 in
theorem OMA.solution : OMA.R_oeis_a212294_R1.H1 := by
  have tw : ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61} : Finset ℕ), isTwinPrime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, ?_⟩ <;> norm_num
  have mk : ∀ s : Finset ℕ, s ⊆ {3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61} → isSum (∑ p ∈ s, p) :=
    fun s hs => ⟨s, fun p hp => tw p (hs hp), rfl⟩
  intro n h1 h2
  interval_cases n
  · convert mk ({3, 7} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({5, 7} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({13} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 11} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 7} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 13} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({17} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({5, 13} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 17} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 13} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 7, 13} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({5, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 17} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({7, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11, 17} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({29} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 29} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 11, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 13, 19} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({5, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 29} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({7, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11, 29} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({41} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 41} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 11, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 13, 31} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({5, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 41} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({7, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 5, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11, 41} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 7, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({11, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 11, 41} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({13, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 11, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({17, 41} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({59} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({17, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({61} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 59} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 17, 43} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 61} : Finset ℕ) (by decide) using 1; decide
  · convert mk ({3, 19, 43} : Finset ℕ) (by decide) using 1; decide
