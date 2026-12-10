import OMAStatements.S_oeis_a236754

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a236754.R1: Number of irregular spirals (non-expanded loop) appearing with n center points.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a236754_R1

open OMA.S_oeis_a236754

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, n % 2 = 1 → (∀ cs : List ℕ, cs.Perm (List.range n) → IsLoop cs) ∧ loopCount n = n.factorial)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n → n % 4 = 0 → (∃ cs : List ℕ, cs.Perm (List.range n) ∧ IsLoop cs) ∧ (∃ cs : List ℕ, cs.Perm (List.range n) ∧ IsExpanded cs))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236754.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a236754_R1
