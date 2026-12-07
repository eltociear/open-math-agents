import OMAReductions.R_oeis_a152484_R1
import Mathlib

/-!
# A152484: the eight exceptions

For `n ≤ 33` a split `n = a + b` has `a, b ≤ 33`; the semiprimes up to `33` are listed by
evaluating `Nat.primeFactorsList`, and no even and odd semiprime from those lists sum to an
exception.
-/

namespace OMA.A152484H1

open OMA.S_oeis_a152484

lemma semi_small {a : ℕ} (h : IsSemiprime a) (ha : a ≤ 33) :
    a ∈ ({4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33} : Finset ℕ) := by
  unfold IsSemiprime at h
  interval_cases a <;> simp_all [Nat.primeFactorsList_ofNat]

end OMA.A152484H1

theorem OMA.solution : OMA.R_oeis_a152484_R1.H1 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  refine ⟨by rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide, ?_⟩
  rintro ⟨a, b, hae, ha, hbo, hb, rfl⟩
  have hab : a + b ≤ 33 := by rcases hn with h | h | h | h | h | h | h | h <;> omega
  have h1 := OMA.A152484H1.semi_small ha (by omega)
  have h2 := OMA.A152484H1.semi_small hb (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | (exact absurd hae (by decide)) | (exact absurd hbo (by decide))
