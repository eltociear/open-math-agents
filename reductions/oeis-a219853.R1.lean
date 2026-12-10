import OMAStatements.S_oeis_a219853

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a219853.R1: Number of 2 X n arrays of the minimum value of corresponding elements and their horizontal or antidiagonal neighbors in a random,

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a219853_R1

open OMA.S_oeis_a219853

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, lag 0 n - 3*lag 1 n + 3*lag 2 n - lag 3 n = numerator n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, sequence (k+6) = 3*sequence (k+5) - 3*sequence (k+4) + sequence (k+3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219853.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219853_R1
