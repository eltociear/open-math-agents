import OMAStatements.S_oeis_a105802

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a105802.R1: Smallest m such that the m-th Fibonacci number has exactly n divisors that are also Fibonacci numbers.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a105802_R1

open OMA.S_oeis_a105802

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ k : ℕ, 3 < k → a (2 * k + 1) = 3 * 2 ^ (Nat.nth Nat.Prime (k - 2) - 1))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, Nat.factorial k % (k + 1) ≠ 0 → a (2 * k + 1) = 3 * 2 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a105802.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a105802_R1
