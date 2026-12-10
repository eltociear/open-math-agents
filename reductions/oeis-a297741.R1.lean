import OMAStatements.S_oeis_a297741

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a297741.R1: The number of distinct positions on an infinite chessboard reachable by the (3,4)-leaper in <= n moves.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a297741_R1

open OMA.S_oeis_a297741

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 10 ≤ n → (a n : ℤ) = 62 * (n : ℤ)^2 + 30 * n - 55)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, coefficient n - 3 * coefficient (n - 1 : ℤ) + 3 * coefficient (n - 2 : ℤ) - coefficient (n - 3 : ℤ) = numerator n)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  ∀ n : ℕ, 13 < n → (a n : ℤ) = 3 * (a (n-1) : ℤ) - 3 * (a (n-2) : ℤ) + a (n-3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a297741.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a297741_R1
