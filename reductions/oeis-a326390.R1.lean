import OMAStatements.S_oeis_a326390

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a326390.R1: The number of ways of seating n people around a table for the second time so that k pairs are maintained. T(n,k) read by rows.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a326390_R1

open Filter Topology

open OMA.S_oeis_a326390

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  ((∀ n : ℕ, 3 ≤ n → mean n = 2/((n:ℝ)-1)+2) ∧ Tendsto mean atTop (𝓝 2))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → entry n (n-2) = n^2*(n-3))

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  (∀ n : ℕ, 4 < n → (entry n (n-3):ℚ) = 3/4*(n:ℚ)^4 + 6*(n:ℚ)^3 + 2/3*(n:ℚ)^2 - 14*(n:ℚ) + 6)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a326390.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a326390_R1
