import OMAStatements.S_oeis_a285613

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a285613.R1: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular au

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a285613_R1

open PowerSeries

open OMA.S_oeis_a285613

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (PowerSeries.mk a * ((1 - 10 * X) * (1 - 10 * X ^ 2)) = (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (10 ^ n - 10 ^ (n / 2)) / 9)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10 ^ ((n + 1) / 2)) / 9)

/-- Step H4: conjunct 4 of the statement's `main`, copied verbatim -/
def H4 : Prop :=
  (∀ n : ℕ, 2 < n → a n = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a285613.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a285613_R1
