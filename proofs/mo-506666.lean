import OMAStatements.S_mo_506666
import Mathlib

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.SemilatticeInf

/-- The cartesian preorder category Prop admits no trace: tracing True ∧ False ≤ False ∧ False over X = False would give True ≤ False. -/
theorem OMA.solution : type_of% @main := by
  intro h
  obtain ⟨T⟩ := @h Prop _ _ CartesianMonoidalCategory.toSymmetricCategory
  have hle : ((True : Prop) ⊗ False) ⟶ (False ⊗ False) :=
    homOfLE (fun hp => (show True ⊓ False from hp).2.elim)
  exact (leOfHom (T.tr (A := True) (B := False) False hle)) trivial
