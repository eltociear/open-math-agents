import OMAStatements.S_oeis_a239358

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a239358.R1: Number of n X 5 0..2 arrays with no element equal to one plus the sum of elements to its left or one plus the sum of elements abov

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a239358_R1

open PowerSeries Finset

open OMA.S_oeis_a239358

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 = X * (6 - 8 * X + 4 * X ^ 2 + 4 * X ^ 3 - 20 * X ^ 5 + 22 * X ^ 6 - X ^ 7 - 7 * X ^ 8 + 6 * X ^ 9 + X ^ 11)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239358.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a239358_R1
