import OMAStatements.S_oeis_a211343

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a211343.R1: Triangle read by rows: T(n,k), n >= 1, k >= 1, in which column k lists the positive integers interleaved with k-1 zeros, and the f

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a211343_R1

open OMA.S_oeis_a211343

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k * (k + 1) / 2 ≤ n → 0 < T n k → ∑ i ∈ Finset.range k, (T n k + i) = n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ A109814 n ∧ A109814 n * (A109814 n + 1) / 2 ≤ n ∧ 0 < T n (A109814 n) ∧ ∀ k, A109814 n < k → k * (k + 1) / 2 ≤ n → T n k = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211343.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a211343_R1
