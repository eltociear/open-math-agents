import OMAStatements.S_oeis_a287191

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a287191.R1: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular au

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a287191_R1

open PowerSeries

open OMA.S_oeis_a287191

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = 1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 2 < n → (a n : ℚ) = 1 / 180 * (-10 + 89 * (-10) ^ n + 10 * (-1) ^ n + 109 * 10 ^ n))

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 4 < n → a n = 101 * a (n - 2) - 100 * a (n - 4))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a287191.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a287191_R1
