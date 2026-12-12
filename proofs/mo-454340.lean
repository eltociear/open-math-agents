import OMAStatements.S_mo_454340
import Mathlib

namespace OMA.P_mo_454340

lemma lemA (p q K : ℝ) (h : ∀ x : ℝ, (p * x + q) ^ 2 ≤ K) : p = 0 := by
  by_contra hp
  have h0 := h 0
  have hK : 0 ≤ K := le_trans (sq_nonneg _) h0
  have h1 := h ((K + 1 - q) / p)
  have e : p * ((K + 1 - q) / p) + q = K + 1 := by
    field_simp
    ring
  rw [e] at h1
  nlinarith

lemma lemB (q K : ℝ) (h : ∀ y : ℝ, 0 < y → q ^ 2 ≤ K * y ^ 2) : q = 0 := by
  by_contra hq
  have hq2 : 0 < q ^ 2 := by positivity
  have h1 := h 1 one_pos
  have hK : 0 < K := by nlinarith
  have hy : 0 < |q| / (K + 1) := div_pos (abs_pos.2 hq) (by linarith)
  have h2 := h _ hy
  rw [div_pow, sq_abs] at h2
  have h3 : K * (q ^ 2 / (K + 1) ^ 2) < q ^ 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hq2 (show (0 : ℝ) < K ^ 2 + K + 1 by nlinarith)]
  linarith

end OMA.P_mo_454340

open UpperHalfPlane OMA.P_mo_454340 in
/-- Bounded displacement bounds cosh of the distance; evaluating at points x + iy forces the lower-left entry to vanish, then the diagonal entries to agree and the upper-right entry to vanish, so g acts trivially. -/
theorem OMA.solution : type_of% @OMA.S_mo_454340.main := by
  intro g ⟨M, hM⟩ z0
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = g 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = g 0 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = g 1 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = g 1 1 := ⟨_, rfl⟩
  have hdet : a * d - b * c = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    rw [ha, hb, hc, hd]
    exact h
  have hco : ∀ z : ℍ, (↑(g • z) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
    intro z
    rw [coe_specialLinearGroup_apply, ha, hb, hc, hd]
    rfl
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.cosh M := ⟨_, rfl⟩
  have hmain : ∀ z : ℍ, ((g • z).re - z.re) ^ 2 + (g • z).im ^ 2 + z.im ^ 2 ≤
      C * (2 * (g • z).im * z.im) := by
    intro z
    have h1 : Real.cosh (dist (g • z) z) ≤ C := by
      rw [hC]
      apply Real.cosh_le_cosh.2
      rw [abs_of_nonneg dist_nonneg]
      exact (hM z).trans (le_abs_self M)
    rw [cosh_dist', div_le_iff₀ (mul_pos (mul_pos two_pos (g • z).im_pos) z.im_pos)] at h1
    exact h1
  have hRI : ∀ z : ℍ,
      (g • z).re * (c * z.re + d) - (g • z).im * (c * z.im) = a * z.re + b ∧
      (g • z).re * (c * z.im) + (g • z).im * (c * z.re + d) = a * z.im := by
    intro z
    have hden : (c : ℂ) * z + d ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      have hre := congrArg Complex.re h
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, coe_im,
        coe_re, zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero,
        Complex.zero_re] at him hre
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 him with h | h
        · exact h
        · exact absurd h z.im_ne_zero
      rw [hc0] at hre hdet
      have hd0 : d = 0 := by linarith
      rw [hd0] at hdet
      norm_num at hdet
    have E : (↑(g • z) : ℂ) * ((c : ℂ) * z + d) = (a : ℂ) * z + b := by
      rw [hco, div_mul_cancel₀ _ hden]
    have hre := congrArg Complex.re E
    have him := congrArg Complex.im E
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, coe_im,
      coe_re, zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero] at him hre
    exact ⟨by linear_combination hre, by linear_combination him⟩
  have hc0 : c = 0 := by
    apply lemA c d (2 * C)
    intro x
    obtain ⟨z, hzr, hzi⟩ : ∃ z : ℍ, z.re = x ∧ z.im = 1 :=
      ⟨mk ⟨x, 1⟩ (by simp), rfl, rfl⟩
    obtain ⟨hR, hI⟩ := hRI z
    have hH := hmain z
    have hv := (g • z).im_pos
    rw [hzr, hzi] at hR hI hH
    generalize (g • z).re = u at hR hI hH
    generalize (g • z).im = v at hR hI hH hv
    have hN : ((c * x + d) ^ 2 + c ^ 2) * v = 1 := by
      linear_combination (c * x + d) * hI - c * hR + hdet
    have h2 : 1 ≤ 2 * C * v := by nlinarith [sq_nonneg (u - x), sq_nonneg v]
    have hNnn : 0 ≤ (c * x + d) ^ 2 + c ^ 2 := by positivity
    have h3 : ((c * x + d) ^ 2 + c ^ 2) * (2 * C * v) = 2 * C := by
      linear_combination (2 * C) * hN
    have h4 := mul_le_mul_of_nonneg_left h2 hNnn
    rw [h3, mul_one] at h4
    linarith [sq_nonneg c]
  have had : a * d = 1 := by
    rw [hc0] at hdet
    linarith
  have key : ∀ x y : ℝ, 0 < y → ((a - d) * x + b) ^ 2 ≤ 2 * C * y ^ 2 := by
    intro x y hy
    obtain ⟨z, hzr, hzi⟩ : ∃ z : ℍ, z.re = x ∧ z.im = y := ⟨mk ⟨x, y⟩ hy, rfl, rfl⟩
    obtain ⟨hR, hI⟩ := hRI z
    have hH := hmain z
    have hv := (g • z).im_pos
    rw [hzr, hzi, hc0] at hR hI
    rw [hzr, hzi] at hH
    generalize (g • z).re = u at hR hI hH
    generalize (g • z).im = v at hR hI hH hv
    have e1 : d * (u - x) = (a - d) * x + b := by linear_combination hR
    have e2 : d * v = a * y := by linear_combination hI
    have h3 : (u - x) ^ 2 ≤ 2 * C * v * y := by nlinarith [sq_nonneg v, sq_nonneg y]
    have h4 : d ^ 2 * (u - x) ^ 2 ≤ d ^ 2 * (2 * C * v * y) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg d)
    have h5 : d ^ 2 * (2 * C * v * y) = 2 * C * y ^ 2 := by
      have e : d ^ 2 * (2 * C * v * y) = 2 * C * (d * v) * d * y := by ring
      rw [e, e2]
      linear_combination (2 * C * y ^ 2) * had
    have h6 : (d * (u - x)) ^ 2 = d ^ 2 * (u - x) ^ 2 := by ring
    rw [← e1, h6]
    linarith
  have hadEq : a - d = 0 := lemA (a - d) b (2 * C) (fun x => by
    have := key x 1 one_pos
    simpa using this)
  have hb0 : b = 0 := lemB b (2 * C) (fun y hy => by
    have := key 0 y hy
    simpa using this)
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at had
  have hadd : a = d := by linarith
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  apply UpperHalfPlane.ext
  rw [hco, hc0, hb0, hadd, Complex.ofReal_zero, zero_mul, zero_add, add_zero,
    mul_div_cancel_left₀ _ hdC]
