import OMAStatements.S_oeis_a071287

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a071287.R1: Numerators of Peirce sequence of order 6.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a071287_R1

open OMA.S_oeis_a071287

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ i : ℕ, (numeratorAt 6 (i + 42) : ℤ) = 2 * (numeratorAt 6 (i + 21) : ℤ) - (numeratorAt 6 i : ℤ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ i : ℕ, numeratorAt 6 i = gfCoeff 21 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1] i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071287.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a071287_R1
