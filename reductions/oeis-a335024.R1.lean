import OMAStatements.S_oeis_a335024

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a335024.R1: Ratios of consecutive terms of A056612.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a335024_R1

open OMA.S_oeis_a335024

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ k < p ∧ n + 1 = p ^ k))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ InA136327 (n + 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335024.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a335024_R1
