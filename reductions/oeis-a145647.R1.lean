import OMAStatements.S_oeis_a145647

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a145647.R1: First differences of A145646.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a145647_R1

open OMA.S_oeis_a145647

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (let x : PowerSeries ℚ := PowerSeries.X
   series * ((1 - x) ^ 2 * (1 + x ^ 2)) =
     x * (2734 - 912 * x + 2735 * x ^ 2 - 912 * x ^ 3))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (gap n : ℂ) = (3646 + (-Complex.I) ^ n + Complex.I ^ n + 7290 * (n : ℂ)) / 4)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 4 < n → gap n = 2 * gap (n-1) - 2 * gap (n-2) + 2 * gap (n-3) - gap (n-4))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a145647.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a145647_R1
