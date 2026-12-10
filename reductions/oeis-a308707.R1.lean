import OMAStatements.S_oeis_a308707

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a308707.R1: a(n) = gcd(n, phi(n) + sigma(n)), where phi is A000010 and sigma is A000203.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a308707_R1

open OMA.S_oeis_a308707

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ m : ℕ, m.Prime → a (m - 1) = 1 → ∃ i : ℕ, m = i ^ 2 + 1)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m → a (m ^ 2) = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308707.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a308707_R1
