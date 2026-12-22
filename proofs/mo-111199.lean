import OMAStatements.S_mo_111199
import Mathlib

namespace OMA.Pre111199
open OMA.S_mo_111199 Complex

theorem fe (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs (n + 1)
    push_cast
    linear_combination -h
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs 0
    push_cast
    linear_combination -h
  have h := riemannZeta_one_sub h1 h2
  rw [show 1 - (1 - s) = s by ring] at h
  rw [h]
  unfold chi
  rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
    Complex.cos_pi_div_two_sub, show -(1 - s) = s - 1 by ring]
  have hmul : ((2 : ℂ) * (Real.pi : ℂ)) ^ (s - 1) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (s - 1)
    simpa using this
  have h2s : (2 : ℂ) ^ (s - 1) * 2 = (2 : ℂ) ^ s := by
    rw [Complex.cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
    field_simp
  rw [hmul, ← h2s]
  ring

/-- The basic quotient `ζ(s̄)/ζ(1-s)`, written with a conjugate. -/
noncomputable def W (s : ℂ) : ℂ := (starRingEnd ℂ) (riemannZeta s) / riemannZeta (1 - s)

theorem one_sub_conj (s : ℂ) : 1 - (starRingEnd ℂ) s = (starRingEnd ℂ) (1 - s) := by
  simp [map_sub]

theorem gP (s : ℂ) : gPlus s = W s + (starRingEnd ℂ) (W s) := by
  unfold gPlus W
  rw [one_sub_conj, riemannZeta_conj, riemannZeta_conj, map_div₀, Complex.conj_conj]

theorem gM (s : ℂ) : gMinus s = W s - (starRingEnd ℂ) (W s) := by
  unfold gMinus W
  rw [one_sub_conj, riemannZeta_conj, riemannZeta_conj, map_div₀, Complex.conj_conj]

theorem W_conj (s : ℂ) : W ((starRingEnd ℂ) s) = (starRingEnd ℂ) (W s) := by
  unfold W
  rw [one_sub_conj, riemannZeta_conj, riemannZeta_conj, map_div₀, Complex.conj_conj]

theorem W_one_sub (s : ℂ) : W (1 - s) = ((starRingEnd ℂ) (W s))⁻¹ := by
  unfold W
  rw [show 1 - (1 - s) = s by ring, map_div₀, Complex.conj_conj, inv_div]

theorem im_add (w : ℂ) : (w + (starRingEnd ℂ) w).im = 0 := by simp

theorem re_sub (w : ℂ) : (w - (starRingEnd ℂ) w).re = 0 := by simp

theorem nsq_add (w : ℂ) : ‖w + (starRingEnd ℂ) w‖ ^ 2 = 4 * w.re ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem nsq_sub (w : ℂ) : ‖w - (starRingEnd ℂ) w‖ ^ 2 = 4 * w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem nsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem sub_zero_iff (w : ℂ) : w - (starRingEnd ℂ) w = 0 ↔ w.im = 0 := by
  rw [Complex.ext_iff]
  simp

theorem add_zero_iff (w : ℂ) : w + (starRingEnd ℂ) w = 0 ↔ w.re = 0 := by
  rw [Complex.ext_iff]
  simp

theorem im_iff_norm (w : ℂ) : w.im = 0 ↔ ‖w + (starRingEnd ℂ) w‖ = 2 * ‖w‖ := by
  have h1 := nsq_add w
  have h2 := nsq w
  constructor
  · intro h
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, h1, h2, h]
    ring
  · intro h
    have h3 : ‖w + (starRingEnd ℂ) w‖ ^ 2 = (2 * ‖w‖) ^ 2 := by rw [h]
    rw [mul_pow, h1, h2] at h3
    have : w.im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp this

theorem inv_conj_im (w : ℂ) (hw : w ≠ 0) : (((starRingEnd ℂ) w)⁻¹).im = 0 ↔ w.im = 0 := by
  have hn : Complex.normSq w ≠ 0 := by simpa [Complex.normSq_eq_zero] using hw
  simp [Complex.inv_im, div_eq_zero_iff, hn]

theorem inv_conj_re (w : ℂ) (hw : w ≠ 0) : (((starRingEnd ℂ) w)⁻¹).re = 0 ↔ w.re = 0 := by
  have hn : Complex.normSq w ≠ 0 := by simpa [Complex.normSq_eq_zero] using hw
  simp [Complex.inv_re, div_eq_zero_iff, hn]

end OMA.Pre111199

open OMA.S_mo_111199 OMA.Pre111199 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro s hs hu
  have hfe := fe s hs
  have hW : ‖W s‖ = ‖chi s‖ := by
    unfold W
    rw [norm_div, RCLike.norm_conj, hfe, norm_mul, mul_div_assoc, div_self (norm_ne_zero_iff.mpr hu),
      mul_one]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [gP]; exact im_add _
  · rw [gM]; exact re_sub _
  · rw [gP, gM, nsq_add, nsq_sub, ← hW, nsq]; ring
  · rw [gM, gP, sub_zero_iff, ← hW]; exact im_iff_norm _
  · rw [gP, gP, W_conj, Complex.conj_conj, add_comm]
  · rw [gM, gM, W_conj, Complex.conj_conj]; ring
  · intro hz
    have hW0 : W s ≠ 0 := by
      unfold W
      exact div_ne_zero ((map_ne_zero _).mpr hz) hu
    constructor
    · rw [gM, gM, W_one_sub, sub_zero_iff, sub_zero_iff]; exact inv_conj_im _ hW0
    · rw [gP, gP, W_one_sub, add_zero_iff, add_zero_iff]; exact inv_conj_re _ hW0
  · intro hre
    have h1 : 1 - s = (starRingEnd ℂ) s := by
      apply Complex.ext
      · simp [hre]; norm_num
      · simp
    have hW1 : W s = 1 := by
      unfold W
      have h2 : riemannZeta (1 - s) = (starRingEnd ℂ) (riemannZeta s) := by
        rw [h1, riemannZeta_conj]
      rw [← h2]
      exact div_self hu
    rw [gM, hW1]
    simp
