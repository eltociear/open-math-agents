import OMAStatements.S_oeis_a255162

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a255162.R1: Rational part of circle radii in nested circles and hexagons (see comment).

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a255162_R1

open OMA.S_oeis_a255162

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → a n = -12 * a (n - 1) + 12 * a (n - 2))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * (12 * PowerSeries.X ^ 2 - 12 * PowerSeries.X - 1) = -2 * (12 * PowerSeries.X + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255162.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a255162_R1
