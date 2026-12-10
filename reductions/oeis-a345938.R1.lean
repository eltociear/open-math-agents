import OMAStatements.S_oeis_a345938

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a345938.R1: a(n) = uphi(n) / gcd(n-1, uphi(n)), where uphi is unitary totient (or unitary phi) function, A047994.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a345938_R1

open OMA.S_oeis_a345938

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → Squarefree n → (a n : ℤ) = A160595 n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ¬ n.Prime → Nat.totient n ∣ n - 1 → a n = 1 ∧ ¬ IsPrimePow n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345938.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a345938_R1
