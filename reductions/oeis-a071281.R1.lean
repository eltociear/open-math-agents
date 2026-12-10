import OMAStatements.S_oeis_a071281

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a071281.R1: Numerators of Peirce sequence of order 3.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a071281_R1

open OMA.S_oeis_a071281

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ i : ℕ, (numeratorAt 3 (i + 12) : ℤ) = 2 * (numeratorAt 3 (i + 6) : ℤ) - (numeratorAt 3 i : ℤ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ i : ℕ, numeratorAt 3 i = gfCoeff 6 [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1] i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071281.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a071281_R1
