import OMAStatements.S_mo_316754
import Mathlib

namespace OMA.P_mo_316754

open OMA.S_mo_316754

def mat (x v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 0, x 1, x 2; v 0, v 1, v 2;
     x 1 * v 2 - x 2 * v 1, x 2 * v 0 - x 0 * v 2, x 0 * v 1 - x 1 * v 0]

theorem mem_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔ M * M.transpose = 1 ∧ M.det = 1 :=
  Matrix.mem_specialOrthogonalGroup_iff.trans (and_congr (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ) Iff.rfl)

theorem mat_mem (x v : Fin 3 → ℝ) (h1 : dotProduct x x = 1) (h2 : dotProduct v v = 1)
    (h3 : dotProduct x v = 0) : mat x v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have e1 : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using h1
  have e2 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using h2
  have e3 : x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h3
  rw [mem_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination e1
        | linear_combination e2
        | linear_combination e3
        | ring1
        | linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * e1 + e2 -
            (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) * e3
  · rw [Matrix.det_fin_three]
    simp [mat]
    linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * e1 + e2 -
            (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) * e3

theorem rows (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    dotProduct (M 0) (M 0) = 1 ∧ dotProduct (M 1) (M 1) = 1 ∧ dotProduct (M 0) (M 1) = 0 := by
  obtain ⟨hT, -⟩ := (mem_iff M).mp hM
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hT 0) 0
    simpa [Matrix.mul_apply, dotProduct] using this
  · have := congrFun (congrFun hT 1) 1
    simpa [Matrix.mul_apply, dotProduct] using this
  · have := congrFun (congrFun hT 0) 1
    simpa [Matrix.mul_apply, dotProduct] using this

theorem mat_rows (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : mat (M 0) (M 1) = M := by
  obtain ⟨hT, hdet⟩ := (mem_iff M).mp hM
  have hadj : M.adjugate = M.transpose := by
    calc M.adjugate = M.adjugate * (M * M.transpose) := by rw [hT, Matrix.mul_one]
      _ = (M.adjugate * M) * M.transpose := by rw [Matrix.mul_assoc]
      _ = M.transpose := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
  rw [Matrix.adjugate_fin_three] at hadj
  have a0 := congrFun (congrFun hadj 0) 2
  have a1 := congrFun (congrFun hadj 1) 2
  have a2 := congrFun (congrFun hadj 2) 2
  simp [Matrix.transpose_apply] at a0 a1 a2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> linarith

theorem cont_mat : Continuous fun p : POC => mat p.1.1 p.1.2 := by
  refine continuous_matrix ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop

noncomputable def homeo : POC ≃ₜ ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  toFun p := ⟨mat p.1.1 p.1.2, mat_mem p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2⟩
  invFun M := ⟨(M.1 0, M.1 1), rows M.1 M.2⟩
  left_inv := by
    rintro ⟨⟨x, v⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · funext j
      fin_cases j <;> simp [mat]
    · funext j
      fin_cases j <;> simp [mat]
  right_inv := by
    intro M
    apply Subtype.ext
    exact mat_rows M.1 M.2
  continuous_toFun := by
    exact cont_mat.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hv : Continuous fun M : ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ) =>
        (M : Matrix (Fin 3) (Fin 3) ℝ) := continuous_subtype_val
    have h0 : Continuous fun M : ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ) =>
        (M : Matrix (Fin 3) (Fin 3) ℝ) 0 := (continuous_apply (0 : Fin 3)).comp hv
    have h1 : Continuous fun M : ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ) =>
        (M : Matrix (Fin 3) (Fin 3) ℝ) 1 := (continuous_apply (1 : Fin 3)).comp hv
    exact h0.prodMk h1

end OMA.P_mo_316754

/-- Send (x, v) to the matrix with rows x, v, x × v; the inverse takes the first two rows, since a special orthogonal matrix equals its cofactor matrix. -/
theorem OMA.solution : type_of% @OMA.S_mo_316754.main :=
  ⟨OMA.P_mo_316754.homeo⟩
