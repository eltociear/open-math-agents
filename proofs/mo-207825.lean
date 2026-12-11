import OMAStatements.S_mo_207825
import Mathlib

namespace OMA.S_mo_207825

theorem matId_mul {F : Type} [Field F] (k : Mat2 F) : matMul matId k = k := by
  funext i j
  fin_cases i <;> simp [matMul, matId]

theorem shell_aux {F : Type} [Field F] (q z : F) (m : ℕ) :
    1 + (∑ k ∈ Finset.range m, (1 - q⁻¹) * z ^ (k + 1)) - q⁻¹ * z ^ (m + 1) =
      (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (m + 1), z ^ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => z ^ k) (m + 1), mul_add, ← ih]
    ring

theorem shell_eq {F : Type} [Field F] (q z : F) (n : ℕ) :
    shellWhittaker q z n = (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) :=
  shell_aux q z (2 * n)

end OMA.S_mo_207825

open OMA.S_mo_207825 in
/-- Direct entrywise matrix computation for parts 1 and 2; part 3 by induction plus geometric sums. -/
theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  intro F _
  refine ⟨?_, ?_, ?_⟩
  · intro a u ha
    simp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, slW0]
    · simp [matDet, slUpper]
    · simp [matDet, slLower]
    · simp [matDet, slDiag, ha]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j; fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slUpper, slDiag, slLower] <;> field_simp <;> ring
    · funext i j; fin_cases i <;> fin_cases j <;>
        simp [matMul, slDiag, slLower, ha] <;> field_simp <;> ring
    · funext i j; fin_cases i <;> fin_cases j <;>
        simp [matMul, slW0, slUpper, slW0Inv, slLower]
    · field_simp
  · intro x hx
    have hdec : slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [matMul, slBorel, slDiag, slUpper, iwasawaK, slLower, hx]
    refine ⟨?_, ?_, hdec, ?_⟩
    · simp [matDet, slBorel, matMul, slDiag, slUpper, hx]
    · simp [matDet, iwasawaK]
    · intro inO χ f0 h0 h1 hm1 hB hK
      constructor
      · intro hxO
        calc f0 (slLower x) = f0 (matMul matId (slLower x)) := by rw [matId_mul]
          _ = f0 matId := hK _ _ (by simp [matDet, slLower]) (by
              intro i j; fin_cases i <;> fin_cases j <;> simp [slLower] <;> assumption)
      · intro hxO
        rw [hdec, hB x⁻¹ x (iwasawaK x) (inv_ne_zero hx)]
        congr 1
        calc f0 (iwasawaK x) = f0 (matMul matId (iwasawaK x)) := by rw [matId_mul]
          _ = f0 matId := hK _ _ (by simp [matDet, iwasawaK]) (by
              intro i j; fin_cases i <;> fin_cases j <;> simp [iwasawaK] <;> assumption)
  · intro q z n
    refine ⟨shell_eq q z n, ?_, ?_⟩
    · rw [shell_eq, mul_left_comm, mul_comm (1 - z), geom_sum_mul_neg]
    · intro α hα
      rw [shell_eq]
      have key : α ^ (2 * n) * (∑ k ∈ Finset.range (2 * n + 1), (α⁻¹ ^ 2) ^ k) =
          sl2CrystalSum α n := by
        unfold sl2CrystalSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ 2 * n := by simp at hk; omega
        have h1 : α ^ (2 * n) = α ^ (2 * n - k) * α ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk']
        have h2 : α ^ k * α⁻¹ ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
        rw [h1, ← pow_mul, pow_mul', sq]
        linear_combination (α ^ (2 * n - k) * α⁻¹ ^ k) * h2
      rw [← key]
      ring
