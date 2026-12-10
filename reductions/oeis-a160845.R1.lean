import OMAStatements.S_oeis_a160845

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a160845.R1: Number of lines through at least 2 points of a 5 X n grid of points.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a160845_R1

open OMA.S_oeis_a160845

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, lag 0 n - lag 1 n - lag 3 n + lag 5 n + lag 7 n - lag 8 n = numerator n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, sequence (k+8) = sequence (k+7) + sequence (k+5) - sequence (k+3) - sequence (k+1) + sequence (k+0))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160845.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a160845_R1
