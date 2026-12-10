import OMAStatements.S_oeis_a322055

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a322055.R1: Number of ON cells after n generations of two-dimensional automaton based on knight moves (see Comments for definition; here a cel

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a322055_R1

open PowerSeries

open OMA.S_oeis_a322055

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  mk (fun n => (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) = (1 + 8 * X + 32 * X ^ 2 + 32 * X ^ 3 + 70 * X ^ 4 + 24 * X ^ 5 + 72 * X ^ 6 + 49 * X ^ 8 - 8 * X ^ 10 + 16 * X ^ 11 - 8 * X ^ 12 : PowerSeries ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322055.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a322055_R1
