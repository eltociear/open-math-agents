import OMAStatements.S_oeis_a084991

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a084991.R1: Palindromes which can be written as a sum of two prime numbers.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a084991_R1

open OMA.S_oeis_a084991

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ k : ℕ, IsPal k → Odd k → (InSeq k ↔ (k - 2).Prime))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ((∀ n : ℕ, Even n → 2 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) → ∀ k : ℕ, IsPal k → Even k → 2 < k → InSeq k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084991.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a084991_R1
