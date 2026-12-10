import OMAStatements.S_oeis_a283355

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a283355.R1: Binary representation of the x-axis, from the left edge to the origin, of the n-th stage of growth of the two-dimensional cellular

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a283355_R1

open PowerSeries

open OMA.S_oeis_a283355

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (PowerSeries.mk a * ((1 - X) * (1 - 10 * X) * (1 + 10 * X)) = 1 + 9 * X - 10 * X ^ 2 + 11 * X ^ 3 - 10 * X ^ 4 + 9 * X ^ 5 + 100 * X ^ 7)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 4 < n → (a n : ℚ) = (-20000 - 99 * (-10) ^ n + 18101 * 10 ^ n) / 18000)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 5 < n → a n = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283355.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a283355_R1
