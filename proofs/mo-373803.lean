import OMAStatements.S_mo_373803
import Mathlib

/-- Over the algebraically closed field ℂ Mathlib gives an eigenvalue; over ℝ the rotation by a quarter turn has none since an eigenvector would satisfy (1+μ²)v = 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  refine ⟨fun V _ _ _ _ T => Module.End.exists_eigenvalue T, ?_⟩
  refine ⟨Matrix.toLin' !![0, -1; 1, 0], fun μ hμ => ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hv.apply_eq_smul
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have e : v 0 * (1 + μ ^ 2) = 0 := by linear_combination h1 - μ * h0
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.1 e with h' | h'
    · exact h'
    · nlinarith [sq_nonneg μ]
  have hv1 : v 1 = 0 := by rw [hv0] at h0; linarith
  apply hv.2
  ext i
  fin_cases i <;> simp [hv0, hv1]
