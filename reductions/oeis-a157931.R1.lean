import OMAStatements.S_oeis_a157931

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a157931.R1: Numbers that are both the sum and the product of two primes.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a157931_R1

open OMA.S_oeis_a157931

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, Odd n → (IsSumTwoPrimes n ↔ (n - 2).Prime))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (Goldbach → ∀ n : ℕ, (InSeq n ↔ (IsProdTwoPrimes n ∧ (Even n ∨ ∃ p : ℕ, p.Prime ∧ n = p + 2))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157931.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a157931_R1
