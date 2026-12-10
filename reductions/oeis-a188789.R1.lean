import OMAStatements.S_oeis_a188789

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a188789.R1: Number of 6-step self-avoiding walks on an n X n X n X n 4-cube summed over all starting positions.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a188789_R1

open OMA.S_oeis_a188789

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, sequence (k+9) = 5*sequence (k+8) - 10*sequence (k+7) + 10*sequence (k+6) - 5*sequence (k+5) + sequence (k+4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188789.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a188789_R1
