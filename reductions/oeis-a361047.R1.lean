import OMAStatements.S_oeis_a361047

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a361047.R1: Expansion of g.f. A(x) satisfying A(x) = Series_Reversion(x - x³A'(x)²).

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a361047_R1

open OMA.S_oeis_a361047

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∃ A : PowerSeries ℤ, SatisfiesA361047 A)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ A : PowerSeries ℤ, SatisfiesA361047 A → ∀ n : ℕ, (A.coeff (2 * n + 1) % 3 = 1 ↔ ∃ k : ℕ, n = (3 ^ k - 1) / 2) ∧ ((¬ ∃ k : ℕ, n = (3 ^ k - 1) / 2) → A.coeff (2 * n + 1) % 3 = 0))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361047.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a361047_R1
