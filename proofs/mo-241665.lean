import OMAStatements.S_mo_241665
import Mathlib

/-- A finitely generated torsion-free module over the PID ℤ has a finite basis; use its coordinate equivalence. -/
theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  exact ⟨n, ⟨b.equivFun.toAddEquiv⟩⟩
