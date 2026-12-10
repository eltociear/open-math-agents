import OMAStatements.S_oeis_a234309

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a234309.R1: a(n) = |2 < k <= n/2: 2^(phi(k)) + 2^(phi(n-k)) - 1 is prime|, where phi(.) is Euler's totient function.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a234309_R1

open OMA.S_oeis_a234309

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ k : ℕ, 2 < k ∧ 2 * k ≤ n ∧ (2 ^ Nat.totient k + 2 ^ Nat.totient (n - k) - 1).Prime)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → (∃ k : ℕ, 0 < k ∧ k < n ∧ (2 ^ k + 2 ^ Nat.totient (n - k) - 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < n ∧ (2 ^ ArithmeticFunction.sigma 1 j + 2 ^ Nat.totient (n - j) - 1).Prime))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234309.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a234309_R1
