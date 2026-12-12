import OMAStatements.S_mo_223687
import Mathlib

/-- Vieta's formula `MvPolynomial.prod_C_add_X_eq_sum_esymm` on `Fin n` plus symmetry of `esymm`. -/
theorem OMA.solution : type_of% @OMA.S_mo_223687.main := by
  intro R _ n
  refine ⟨?_, fun k σ => MvPolynomial.esymm_isSymmetric (Fin n) R k σ⟩
  have h := MvPolynomial.prod_C_add_X_eq_sum_esymm (R := R) (σ := Fin n)
  simpa [Fintype.card_fin] using h
