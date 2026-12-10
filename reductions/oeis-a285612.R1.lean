import OMAStatements.S_oeis_a285612

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a285612.R1: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular au

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a285612_R1

open PowerSeries

open OMA.S_oeis_a285612

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (PowerSeries.mk a * ((1 - X) * (1 - 10 * X ^ 2)) = (1 - X ^ 2 + 10 * X ^ 4 : PowerSeries ℤ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 10 * (10 ^ (n / 2) - 1) / 9)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ ((n + 1) / 2) - 10) / 9)

/-- Step H4: conjunct 4 of the statement's `main`, copied verbatim -/
def H4 : Prop :=
  (∀ n : ℕ, 2 < n → a n = a (n - 1) + 10 * a (n - 2) - 10 * a (n - 3))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a285612.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a285612_R1
