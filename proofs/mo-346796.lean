import OMAStatements.S_mo_346796
import Mathlib

namespace OMA.P_mo_346796

open MeasureTheory
open scoped InnerProductSpace Real

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

noncomputable def Gk (α s : ℝ) (j : Fin 3) (x ξ : E3) : ℂ :=
  Complex.I * (ξ j : ℂ) *
    Complex.exp (-((s * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))

noncomputable def Kk (α s : ℝ) (j : Fin 3) (x : E3) : ℂ :=
  ((2 * (π : ℂ)) ^ 3)⁻¹ * ∫ ξ : E3, Gk α s j x ξ

theorem Gk_scale (α t L : ℝ) (ht : 0 < t) (hLpos : 0 < L) (hLpow : L ^ (2 * α) = t⁻¹)
    (j : Fin 3) (x η : E3) :
    Gk α t j x (L • η) = (L : ℂ) * Gk α 1 j (L • x) η := by
  have h1 : t * ‖L • η‖ ^ (2 * α) = 1 * ‖η‖ ^ (2 * α) := by
    rw [norm_smul, Real.norm_of_nonneg hLpos.le, Real.mul_rpow hLpos.le (norm_nonneg _), hLpow,
      ← mul_assoc, mul_inv_cancel₀ ht.ne']
  have h2 : ⟪L • η, x⟫_ℝ = ⟪η, L • x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have h3 : (L • η) j = L * η j := by simp
  unfold Gk
  rw [h1, h2, h3]
  push_cast
  ring

theorem Kk_scale (α t L : ℝ) (ht : 0 < t) (hLpos : 0 < L) (hLpow : L ^ (2 * α) = t⁻¹)
    (j : Fin 3) (x : E3) :
    Kk α t j x = (L : ℂ) ^ 4 * Kk α 1 j (L • x) := by
  have h := Measure.integral_comp_smul (volume : Measure E3) (Gk α t j x) L
  simp only [Gk_scale α t L ht hLpos hLpow j x, finrank_euclideanSpace_fin] at h
  rw [integral_const_mul, abs_of_pos (by positivity), Complex.real_smul] at h
  push_cast at h
  have hne : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hne3 : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have h' : ∫ ξ : E3, Gk α t j x ξ = (L : ℂ) ^ 4 * ∫ ξ : E3, Gk α 1 j (L • x) ξ := by
    calc ∫ ξ : E3, Gk α t j x ξ
        = (L : ℂ) ^ 3 * (((L : ℂ) ^ 3)⁻¹ * ∫ ξ : E3, Gk α t j x ξ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hne3, one_mul]
      _ = (L : ℂ) ^ 3 * ((L : ℂ) * ∫ ξ : E3, Gk α 1 j (L • x) ξ) := by rw [← h]
      _ = (L : ℂ) ^ 4 * ∫ ξ : E3, Gk α 1 j (L • x) ξ := by ring
  unfold Kk
  rw [h']
  ring

theorem norm_scale (α t L : ℝ) (ht : 0 < t) (hLpos : 0 < L) (hLpow : L ^ (2 * α) = t⁻¹)
    (j : Fin 3) (x : E3) :
    ‖Kk α t j x‖ = L ^ 4 * ‖Kk α 1 j (L • x)‖ := by
  rw [Kk_scale α t L ht hLpos hLpow j x, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hLpos.le]

theorem int_scale (α t L : ℝ) (ht : 0 < t) (hLpos : 0 < L) (hLpow : L ^ (2 * α) = t⁻¹)
    (j : Fin 3) :
    ∫ x : E3, ‖Kk α t j x‖ = L * ∫ y : E3, ‖Kk α 1 j y‖ := by
  have h := Measure.integral_comp_smul (volume : Measure E3) (fun y => ‖Kk α 1 j y‖) L
  simp only [finrank_euclideanSpace_fin] at h
  rw [abs_of_pos (by positivity), smul_eq_mul] at h
  have hL4 : L ^ 4 * (L ^ 3)⁻¹ = L := by
    rw [show L ^ 4 = L * L ^ 3 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hLpos.ne'),
      mul_one]
  simp only [norm_scale α t L ht hLpos hLpow j]
  rw [integral_const_mul, h, ← mul_assoc, hL4]

theorem conv_bound (α t L : ℝ) (ht : 0 < t) (hLpos : 0 < L) (hLpow : L ^ (2 * α) = t⁻¹)
    (j : Fin 3) (φ : E3 → ℂ) (M : ℝ) (hφ : ∀ y, ‖φ y‖ ≤ M)
    (h1 : Integrable (fun y : E3 => ‖Kk α 1 j y‖)) (x : E3) :
    ‖∫ y : E3, Kk α t j (x - y) * φ y‖ ≤ L * (∫ z : E3, ‖Kk α 1 j z‖) * M := by
  have hInt : Integrable (fun y : E3 => ‖Kk α t j y‖) := by
    have h2 := (h1.comp_smul hLpos.ne').const_mul (L ^ 4)
    refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
    exact (norm_scale α t L ht hLpos hLpow j y).symm
  have hInt2 : Integrable (fun y : E3 => ‖Kk α t j (x - y)‖ * M) :=
    (hInt.comp_sub_left x).mul_const M
  calc ‖∫ y : E3, Kk α t j (x - y) * φ y‖
      ≤ ∫ y : E3, ‖Kk α t j (x - y) * φ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E3, ‖Kk α t j (x - y)‖ * M := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
          hInt2 (Filter.Eventually.of_forall fun y => ?_)
        show ‖Kk α t j (x - y) * φ y‖ ≤ ‖Kk α t j (x - y)‖ * M
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _)
    _ = (∫ y : E3, ‖Kk α t j (x - y)‖) * M := integral_mul_const _ _
    _ = (∫ z : E3, ‖Kk α t j z‖) * M := by
        rw [integral_sub_left_eq_self (fun z => ‖Kk α t j z‖) volume x]
    _ = L * (∫ z : E3, ‖Kk α 1 j z‖) * M := by rw [int_scale α t L ht hLpos hLpow j]

end OMA.P_mo_346796

/-- substitute `ξ = t ^ (-1 / (2α)) • η` in the Fourier integral (Haar scaling in dimension 3), then scale and translate the `L¹` norm -/
theorem OMA.solution : type_of% @OMA.S_mo_346796.main := by
  intro α t hα ht K j
  have hLpos : 0 < t ^ (-(2 * α)⁻¹) := Real.rpow_pos_of_pos ht _
  have hLpow : (t ^ (-(2 * α)⁻¹)) ^ (2 * α) = t⁻¹ := by
    rw [← Real.rpow_mul ht.le, neg_mul, inv_mul_cancel₀ (mul_pos two_pos hα).ne',
      Real.rpow_neg_one]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · exact OMA.P_mo_346796.Kk_scale α t _ ht hLpos hLpow j x
  · exact OMA.P_mo_346796.int_scale α t _ ht hLpos hLpow j
  · intro φ M _ hφ h1 x _
    exact OMA.P_mo_346796.conv_bound α t _ ht hLpos hLpow j φ M hφ h1 x
