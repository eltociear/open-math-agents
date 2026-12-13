import OMAStatements.S_mo_307174
import Mathlib

namespace OMA.P_mo_307174

def g : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
def gi : Matrix (Fin 3) (Fin 3) ℂ := !![1, -1, 0; 0, 1, 0; 0, 0, 1]
def E12 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
def E02 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]

lemma hA : gi * E12 * g = E12 + (-1 : ℂ) • E02 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, gi, E12, E02, Matrix.mul_apply, Fin.sum_univ_three]

lemma hB : gi * E02 * g = E02 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, gi, E02, Matrix.mul_apply, Fin.sum_univ_three]

lemma hggi : g * gi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, gi, Matrix.mul_apply, Fin.sum_univ_three]

lemma higg : gi * g = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g, gi, Matrix.mul_apply, Fin.sum_univ_three]

lemma hdet : g.det = 1 := by
  simp [g, Matrix.det_fin_three]

lemma hup : ∀ i j : Fin 3, j < i → g i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | (simp at hij; done) | simp [g]

lemma hs02 : ∀ i j : Fin 3, j ≤ i → E02 i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | (simp at hij; done) | simp [E02]

lemma hs12 : ∀ i j : Fin 3, j ≤ i → E12 i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | (simp at hij; done) | simp [E12]

lemma h02 : E02 0 2 = 1 := by simp [E02]

end OMA.P_mo_307174

open OMA.P_mo_307174 in
/-- Conjugating by the unipotent 1 + E01 forces every eigen-form to vanish on (E02, E02), so the form X02 * Y02 is not in the span. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307174.main) := by
  rintro ⟨n, Q, hsym, hadd, hsmul, heig, hspan⟩
  have hq : ∀ k, Q k E02 E02 = 0 := by
    intro k
    obtain ⟨lam, hlam⟩ := heig k g gi hdet hup hggi higg
    have e1 := hlam E02 E02 hs02 hs02
    have e2 := hlam E12 E02 hs12 hs02
    rw [hB] at e1
    rw [hA, hB, hadd, hsmul] at e2
    by_contra hne
    have hl : lam = 1 := by
      have h0 : (lam - 1) * Q k E02 E02 = 0 := by linear_combination (-1 : ℂ) * e1
      rcases mul_eq_zero.1 h0 with h | h
      · linear_combination h
      · exact absurd h hne
    rw [hl] at e2
    exact hne (by linear_combination (-1 : ℂ) * e2)
  obtain ⟨c, hc⟩ := hspan (fun X Y => X 0 2 * Y 0 2) (fun X Y => mul_comm _ _)
    (fun X₁ X₂ Y => by simp [add_mul]) (fun c X Y => by simp [mul_assoc])
  have h1 := hc E02 E02 hs02 hs02
  rw [Finset.sum_eq_zero (fun k _ => by rw [hq k, mul_zero])] at h1
  simp only [h02] at h1
  norm_num at h1
