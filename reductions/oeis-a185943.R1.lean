import OMAStatements.S_oeis_a185943

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a185943.R1: Riordan array ((1/(1-x))^m, xA000108(x)), m = 2.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a185943_R1

open OMA.S_oeis_a185943

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → R n 1 = (A014140 (n - 1) : ℚ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 2 ≤ n → R n 2 = (A014143 (n - 2) : ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185943.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a185943_R1
