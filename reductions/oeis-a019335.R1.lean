import OMAStatements.S_oeis_a019335

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a019335.R1: Primes with primitive root 5.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a019335_R1

open OMA.S_oeis_a019335

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  Filter.Tendsto (fun N : ℕ => (qMod5 N 2 : ℝ) / ((20 / 19 : ℝ) * artinConst * (piMod5 N 2 : ℝ))) Filter.atTop (nhds 1)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Filter.Tendsto (fun N : ℕ => (qMod5 N 3 : ℝ) / ((20 / 19 : ℝ) * artinConst * (piMod5 N 3 : ℝ))) Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019335.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a019335_R1
