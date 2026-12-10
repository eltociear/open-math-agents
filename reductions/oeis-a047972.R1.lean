import OMAStatements.S_oeis_a047972

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a047972.R1: Distance of n-th prime to nearest square.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a047972_R1

open OMA.S_oeis_a047972

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n : ℝ) < Real.sqrt (primeAt n : ℝ))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / Real.sqrt (primeAt n : ℝ)) Filter.atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047972.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a047972_R1
