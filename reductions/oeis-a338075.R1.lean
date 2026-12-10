import OMAStatements.S_oeis_a338075

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a338075.R1: Diagonal terms in the expansion of (1+xyz)/(1-x-y-z).

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a338075_R1

open PowerSeries

open OMA.S_oeis_a338075

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (PowerSeries.mk a = (1 + X) * PowerSeries.mk t)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, (-27 * (n : ℚ) ^ 2 - 27 * (n : ℚ) - 6) * a (n + 1) + (-53 * (n : ℚ) ^ 2 - 214 * (n : ℚ) - 173) * a (n + 2) + (-25 * (n : ℚ) ^ 2 - 179 * (n : ℚ) - 319) * a (n + 3) + ((n : ℚ) ^ 2 + 8 * (n : ℚ) + 16) * a (n + 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338075.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a338075_R1
