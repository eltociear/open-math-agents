import OMAStatements.S_oeis_a029577

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a029577.R1: Number of permutations of an n-set containing a 10-cycle.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a029577_R1

open OMA.S_oeis_a029577

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → n % 10 ≠ 0 → a n = (n : ℚ) * a (n - 1))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k : ℕ, 1 < k → a (10 * k) = a (10 * k - 1) * S k / S (k - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a029577.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a029577_R1
