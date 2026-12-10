import OMAStatements.S_oeis_a219367

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a219367.R1: Number of n X 2 arrays of the minimum value of corresponding elements and their horizontal or vertical neighbors in a random, but

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a219367_R1

open OMA.S_oeis_a219367

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, lag 0 n - 9*lag 1 n + 36*lag 2 n - 84*lag 3 n + 126*lag 4 n - 126*lag 5 n + 84*lag 6 n - 36*lag 7 n + 9*lag 8 n - lag 9 n = numerator n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, sequence (k+10) = 9*sequence (k+9) - 36*sequence (k+8) + 84*sequence (k+7) - 126*sequence (k+6) + 126*sequence (k+5) - 84*sequence (k+4) + 36*sequence (k+3) - 9*sequence (k+2) + sequence (k+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219367.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219367_R1
