import OMAStatements.S_mo_451125
import Mathlib

open OMA.S_mo_451125 in
/-- For g = 1 and z = (-1, 1): the lift h z is c times the rotation matrix R with R² = 1 and
det R = -1, so h(z)² = h(1) = 1 forces c² = 1 while det h z = 1 forces -c² = 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro H
  obtain ⟨h, -, -, hproj⟩ := H 1 (by simp)
  set z : DelignePoints := ((-1 : ℂˣ), (1 : ℂˣ)) with hzdef
  obtain ⟨c, hc⟩ := hproj z
  have hR : rotationRep z = !![0, -Complex.I; Complex.I, 0] := by
    simp only [rotationRep, hzdef, Units.val_neg, Units.val_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hg : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [hg, Matrix.mul_one, Matrix.one_mul, hR] at hc
  have hzz : z * z = 1 := by
    simp [hzdef, Prod.ext_iff]
  have h1 : (h z : Matrix (Fin 2) (Fin 2) ℂ) * (h z) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, hzz, map_one]
    rfl
  have hdet : (h z : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (h z).2
  rw [hc] at h1 hdet
  have e00 := congrFun (congrFun h1 0) 0
  rw [Matrix.det_fin_two] at hdet
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 hdet
  have : (2 : ℂ) = 0 := by linear_combination -e00 - hdet
  norm_num at this
