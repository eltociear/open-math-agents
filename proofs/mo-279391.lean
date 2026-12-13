import OMAStatements.S_mo_279391
import Mathlib

namespace OMA.P_mo_279391
open OMA.S_mo_279391

def dA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
def dB : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
def dP : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

def mk3 (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M * star M = 1) (hd : M.det = 1) : SO3 :=
  ⟨⟨M, Matrix.mem_unitaryGroup_iff.mpr h⟩, hd⟩

def gA : SO3 := mk3 dA
  (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [dA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply])
  (by simp [dA, Matrix.det_fin_three])

def gB : SO3 := mk3 dB
  (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [dB, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply])
  (by simp [dB, Matrix.det_fin_three])

def gP : SO3 := mk3 dP
  (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [dP, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply])
  (by simp [dP, Matrix.det_fin_three])

theorem mat_lemma (W : Matrix (Fin 3) (Fin 3) ℝ) (hA : W * dA = dA * W) (hB : W * dB = dB * W)
    (hP : W * dP = dP * W) (hd : W.det = 1) : W = 1 := by
  have h01 : W 0 1 = 0 := by
    have h := congrFun (congrFun hA 0) 1
    simp [dA, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h02 : W 0 2 = 0 := by
    have h := congrFun (congrFun hA 0) 2
    simp [dA, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h10 : W 1 0 = 0 := by
    have h := congrFun (congrFun hA 1) 0
    simp [dA, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h20 : W 2 0 = 0 := by
    have h := congrFun (congrFun hA 2) 0
    simp [dA, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h12 : W 1 2 = 0 := by
    have h := congrFun (congrFun hB 1) 2
    simp [dB, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h21 : W 2 1 = 0 := by
    have h := congrFun (congrFun hB 2) 1
    simp [dB, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h11 : W 1 1 = W 0 0 := by
    have h := congrFun (congrFun hP 1) 0
    simp [dP, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have h22 : W 2 2 = W 0 0 := by
    have h := congrFun (congrFun hP 2) 1
    simp [dP, Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have hc : W 0 0 * W 0 0 * W 0 0 = 1 := by
    rw [Matrix.det_fin_three, h01, h02, h10, h20, h12, h21, h11, h22] at hd
    linarith
  have h00 : W 0 0 = 1 := by
    have hz : (W 0 0 - 1) * (W 0 0 ^ 2 + W 0 0 + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hz with h | h
    · linarith
    · nlinarith [sq_nonneg (W 0 0 + 1 / 2)]
  rw [h00] at h11 h22
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20, h12, h21, h11, h22, h00]

theorem center_trivial (w : SO3) (hw : ∀ g : SO3, w * g = g * w) : w = 1 := by
  have hA : w.1.1 * dA = dA * w.1.1 := congrArg (fun g : SO3 => g.1.1) (hw gA)
  have hB : w.1.1 * dB = dB * w.1.1 := congrArg (fun g : SO3 => g.1.1) (hw gB)
  have hP : w.1.1 * dP = dP * w.1.1 := congrArg (fun g : SO3 => g.1.1) (hw gP)
  have hd : w.1.1.det = 1 := w.2
  exact Subtype.ext (Subtype.ext (mat_lemma w.1.1 hA hB hP hd))

def z : SU2 := ⟨-1, by
  show (-(1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
  simp [Matrix.det_fin_two]⟩

theorem z_central (g : SU2) : z * g = g * z := by
  apply Subtype.ext
  show (-1 : Matrix.unitaryGroup (Fin 2) ℂ) * g.1 = g.1 * (-1)
  rw [neg_one_mul, mul_neg_one]

theorem z_ne_one : z ≠ 1 := by
  intro h
  have h1 : (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
      = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congrArg (fun g : SU2 => (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h1
  norm_num at h1

end OMA.P_mo_279391

/-- The element -1 of SU(2) is central and nontrivial, while the center of SO(3) is trivial (a central element commutes with two diagonal reflections-pairs and a cyclic permutation, forcing a scalar with cube 1), so no isomorphism exists. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279391.main) := by
  rintro ⟨φ⟩
  have h1 : φ OMA.P_mo_279391.z = 1 := OMA.P_mo_279391.center_trivial _ (fun g => by
    obtain ⟨g', rfl⟩ := φ.surjective g
    rw [← map_mul, ← map_mul, OMA.P_mo_279391.z_central])
  have h2 : OMA.P_mo_279391.z = 1 := φ.injective (by rw [h1, map_one])
  exact OMA.P_mo_279391.z_ne_one h2
