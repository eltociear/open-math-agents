import OMAStatements.S_oeis_a298267

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a298267.R1: a(n) is the maximum number of heptiamonds in a hexagon of order n.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a298267_R1

open PowerSeries

open OMA.S_oeis_a298267

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) = X * (1 + X) * (3 - 2 * X + 4 * X ^ 2 - 2 * X ^ 3 + 3 * X ^ 4))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 9 ≤ n → a n = 2 * a (n - 1) - a (n - 2) + a (n - 7) - 2 * a (n - 8) + a (n - 9))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298267.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a298267_R1
