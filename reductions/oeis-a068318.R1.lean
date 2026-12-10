import OMAStatements.S_oeis_a068318

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a068318.R1: Sum of prime factors of n-th semiprime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a068318_R1

open OMA.S_oeis_a068318

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ k : ℕ, Odd k → ((∃ n : ℕ, 1 ≤ n ∧ a n = k) ↔ (k - 2).Prime))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (Goldbach → ∀ k : ℕ, 4 ≤ k → Even k → ∃ n : ℕ, 1 ≤ n ∧ a n = k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068318.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a068318_R1
