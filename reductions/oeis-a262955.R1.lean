import OMAStatements.S_oeis_a262955

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a262955.R1: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x⁴ - y(y+1)/2 is a pentagonal number (A000326) or twice a pent

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a262955_R1

open OMA.S_oeis_a262955

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ n : ℕ, a n = 1 → n ∈ ({1, 10, 35, 75, 134, 415, 515, 1465, 2365, 3515, 4140} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262955.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a262955_R1
