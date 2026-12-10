import OMAStatements.S_oeis_a282803

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a282803.R1: Decimal representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellul

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a282803_R1

open PowerSeries

open OMA.S_oeis_a282803

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℤ) = 2 ^ (n + 1) - 1)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℤ) = (2 ^ n - 2) / 3)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4))

/-- Step H4: conjunct 4 of the statement's `main`, copied verbatim -/
def H4 : Prop :=
  PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) = 1 + 2 * X + 2 * X ^ 2 - 8 * X ^ 3 + 8 * X ^ 5

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a282803.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a282803_R1
