import OMAStatements.S_oeis_a221078

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a221078.R1: E.g.f.: Sum_(n>=0) tan(nx)ⁿ.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a221078_R1

open OMA.S_oeis_a221078

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ p n : ℕ, p.Prime → p % 4 = 1 → 1 ≤ n → a (n + (p - 1)) ≡ a n [ZMOD p])

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ p n : ℕ, p.Prime → p % 4 = 3 → 1 ≤ n → a (n + 2 * (p - 1)) ≡ a n [ZMOD p])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221078.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a221078_R1
