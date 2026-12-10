import OMAStatements.S_oeis_a211924

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a211924.R1: Number of lower triangular n X n arrays colored with integers 0 upwards introduced in row major order, with no element equal to an

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a211924_R1

open OMA.S_oeis_a211924

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, sequence (k+7) = 6*sequence (k+6) - 15*sequence (k+5) + 20*sequence (k+4) - 15*sequence (k+3) + 6*sequence (k+2) - sequence (k+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211924.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a211924_R1
