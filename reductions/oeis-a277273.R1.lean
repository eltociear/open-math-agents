import OMAStatements.S_oeis_a277273

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a277273.R1: Numbers k such that sigma(k) = sigma(k - d(k)).

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a277273_R1

open OMA.S_oeis_a277273

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ p : ℕ, Good p → InSeq ((p + 2) * (3 * p + 2)))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ k ∈ [55, 119, 1007, 118007, 6120407, 8350007, 13083407, 51875207], InSeq k ∧ ∃ p : ℕ, Good p ∧ k = (p + 2) * (3 * p + 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277273.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a277273_R1
