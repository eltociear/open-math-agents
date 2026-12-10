import OMAStatements.S_oeis_a401759

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a401759.R1: a(n) = number of primes p <= n, taken in decreasing order starting from the largest, that must be tried before reaching the first

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a401759_R1

open OMA.S_oeis_a401759

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, (∃ v, a n = some v) ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ((∀ n : ℕ, 2 ≤ n → ∃ v, a n = some v) ↔ Goldbach)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401759.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a401759_R1
