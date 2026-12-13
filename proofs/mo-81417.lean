import OMAStatements.S_mo_81417
import Mathlib

/-- Direct 2×2 matrix computation; the determinant of `h` equals that of `g`. -/
theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  intro D Dinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hN']
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hN']
  · intro a b c d g h hg
    have hg' : (1 + N * a) * (1 + N * d) - N * b * (N * c) = 1 := by
      simpa [g, Matrix.det_fin_two] using hg
    refine ⟨?_, ?_, ?_⟩
    · have hg2 : g.map (Int.cast : ℤ → ℚ) =
          !![(1 + N * a : ℚ), N * b; N * c, 1 + N * d] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [g]
      have hh2 : h.map (Int.cast : ℤ → ℚ) =
          !![(1 + N * a : ℚ), b; N ^ 2 * c, 1 + N * d] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h]
      rw [hg2, hh2]
      simp only [D, Dinv, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
    · have hh : h.det = (1 + N * a) * (1 + N * d) - b * (N ^ 2 * c) := by
        simp [h, Matrix.det_fin_two]
      rw [hh]
      linear_combination hg'
    · simp [h]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hN'] <;> field_simp
