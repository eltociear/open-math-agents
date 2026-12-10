import OMAStatements.S_oeis_a261541

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a261541.R1: Least positive integer m such that both m and mn belong to the set k>0: prime(k)+2, prime(k)+6, prime(k)+8 are all prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a261541_R1

open OMA.S_oeis_a261541

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ r : ℚ, 0 < r → ∃ m ∈ S 2 6 8, ∃ n ∈ S 2 6 8, r = (m : ℚ) / n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ m ∈ S 4 6 10, ∃ n ∈ S 4 6 10, r = (m : ℚ) / n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261541.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a261541_R1
