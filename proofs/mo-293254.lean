import OMAStatements.S_mo_293254
import Mathlib

namespace OMA.P_mo_293254
open Real

theorem unit_ip (a b c d e f g h : ℝ) (hp : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hq : e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 = 1) :
    -1 ≤ a * e + b * f + c * g + d * h ∧ a * e + b * f + c * g + d * h ≤ 1 := by
  constructor
  · nlinarith [sq_nonneg (a + e), sq_nonneg (b + f), sq_nonneg (c + g), sq_nonneg (d + h)]
  · nlinarith [sq_nonneg (a - e), sq_nonneg (b - f), sq_nonneg (c - g), sq_nonneg (d - h)]

theorem unit_norm (τ θ φ : ℝ) :
    (cos (θ / 2) * cos ((τ + φ) / 2)) ^ 2 + (cos (θ / 2) * sin ((τ + φ) / 2)) ^ 2 +
      (sin (θ / 2) * cos ((τ - φ) / 2)) ^ 2 + (sin (θ / 2) * sin ((τ - φ) / 2)) ^ 2 = 1 := by
  linear_combination (cos (θ / 2)) ^ 2 * Real.cos_sq_add_sin_sq ((τ + φ) / 2) +
    (sin (θ / 2)) ^ 2 * Real.cos_sq_add_sin_sq ((τ - φ) / 2) + Real.cos_sq_add_sin_sq (θ / 2)

/-- The common identity `4(1-λ²)L² = 4(1-λ²)π² + λ²(τ-2π)²`. -/
theorem hmain (lam τ h c L : ℝ) (E1 : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (E2 : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2)
    (E3 : 2 * π + (1 - lam ^ 2) * c * L = τ) :
    4 * (1 - lam ^ 2) * L ^ 2 = 4 * (1 - lam ^ 2) * π ^ 2 + lam ^ 2 * (τ - 2 * π) ^ 2 := by
  linear_combination (1 - lam ^ 2) * E2 - (1 - lam ^ 2) * L ^ 2 * E1 +
    lam ^ 2 * ((1 - lam ^ 2) * c * L + (τ - 2 * π)) * E3

theorem lt_of_sq_lt {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hne
  have h1 := mul_self_le_mul_self hy (not_lt.1 hne)
  nlinarith

theorem le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hne
  have h1 := mul_self_lt_mul_self hy (not_le.1 hne)
  nlinarith

end OMA.P_mo_293254

open Real OMA.S_mo_293254 OMA.P_mo_293254

/-- Trigonometric identities (half-angle formulas and `cos² + sin² = 1`) give the embedding, the
pulled-back metric and the inner product; the bi-Lipschitz bounds are sums of squares; the geodesic
length formulas follow from the polynomial identity `4(1-λ²)L² = 4(1-λ²)π² + λ²(τ-2π)²`. -/
theorem OMA.solution : type_of% @OMA.S_mo_293254.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro τ θ φ
    exact unit_norm τ θ φ
  · intro τ θ φ t dτ dθ dφ hτ hθ hφ
    have hh : HasDerivAt (fun s => θ s / 2) (dθ / 2) t := hθ.div_const 2
    have ha : HasDerivAt (fun s => (τ s + φ s) / 2) ((dτ + dφ) / 2) t := (hτ.add hφ).div_const 2
    have hb : HasDerivAt (fun s => (τ s - φ s) / 2) ((dτ - dφ) / 2) t := (hτ.sub hφ).div_const 2
    have h1 : HasDerivAt (fun s => cos (θ s / 2) * cos ((τ s + φ s) / 2))
        (-sin (θ t / 2) * (dθ / 2) * cos ((τ t + φ t) / 2) +
          cos (θ t / 2) * (-sin ((τ t + φ t) / 2) * ((dτ + dφ) / 2))) t := hh.cos.mul ha.cos
    have h2 : HasDerivAt (fun s => cos (θ s / 2) * sin ((τ s + φ s) / 2))
        (-sin (θ t / 2) * (dθ / 2) * sin ((τ t + φ t) / 2) +
          cos (θ t / 2) * (cos ((τ t + φ t) / 2) * ((dτ + dφ) / 2))) t := hh.cos.mul ha.sin
    have h3 : HasDerivAt (fun s => sin (θ s / 2) * cos ((τ s - φ s) / 2))
        (cos (θ t / 2) * (dθ / 2) * cos ((τ t - φ t) / 2) +
          sin (θ t / 2) * (-sin ((τ t - φ t) / 2) * ((dτ - dφ) / 2))) t := hh.sin.mul hb.cos
    have h4 : HasDerivAt (fun s => sin (θ s / 2) * sin ((τ s - φ s) / 2))
        (cos (θ t / 2) * (dθ / 2) * sin ((τ t - φ t) / 2) +
          sin (θ t / 2) * (cos ((τ t - φ t) / 2) * ((dτ - dφ) / 2))) t := hh.sin.mul hb.sin
    refine ⟨_, _, _, _, h1, h2, h3, h4, ?_⟩
    have hc : cos (θ t) = 2 * cos (θ t / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr 1
      ring
    have hs : sin (θ t) = 2 * sin (θ t / 2) * cos (θ t / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    simp only [bergerQuad]
    rw [hc, hs]
    linear_combination
      (sin (θ t / 2) ^ 2 * (dθ / 2) ^ 2 + cos (θ t / 2) ^ 2 * ((dτ + dφ) / 2) ^ 2) *
        Real.cos_sq_add_sin_sq ((τ t + φ t) / 2) +
      (cos (θ t / 2) ^ 2 * (dθ / 2) ^ 2 + sin (θ t / 2) ^ 2 * ((dτ - dφ) / 2) ^ 2) *
        Real.cos_sq_add_sin_sq ((τ t - φ t) / 2) +
      (1 / 4 : ℝ) * (dθ ^ 2 + dτ ^ 2 + dφ ^ 2 - 2 * dτ * dφ - 4 * cos (θ t / 2) ^ 2 * dφ ^ 2) *
        Real.cos_sq_add_sin_sq (θ t / 2)
  · intro τ₁ θ₁ φ₁ τ₂ θ₂ φ₂
    dsimp only [eulerMap]
    have hp := unit_norm τ₁ θ₁ φ₁
    have hq := unit_norm τ₂ θ₂ φ₂
    obtain ⟨hlo, hhi⟩ := unit_ip _ _ _ _ _ _ _ _ hp hq
    refine ⟨?_, hlo, hhi, Real.cos_arccos hlo hhi⟩
    have ea : ((τ₂ - τ₁) + (φ₂ - φ₁)) / 2 = (τ₂ + φ₂) / 2 - (τ₁ + φ₁) / 2 := by ring
    have eb : ((τ₂ - τ₁) - (φ₂ - φ₁)) / 2 = (τ₂ - φ₂) / 2 - (τ₁ - φ₁) / 2 := by ring
    rw [ea, eb, Real.cos_sub, Real.cos_sub]
    ring
  · intro lam θ dτ dθ dφ hlam
    simp only [bergerQuad]
    have hA : 0 ≤ (dτ + cos θ * dφ) ^ 2 := sq_nonneg _
    have hB : 0 ≤ dθ ^ 2 + sin θ ^ 2 * dφ ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_total 1 lam with h | h
      · rw [min_eq_left h]
        have hl2 : 0 ≤ lam ^ 2 - 1 := by nlinarith
        nlinarith [mul_nonneg hl2 hA]
      · rw [min_eq_right h]
        have hl2 : 0 ≤ 1 - lam ^ 2 := by nlinarith
        nlinarith [mul_nonneg hl2 hB]
    · rcases le_total 1 lam with h | h
      · rw [max_eq_right h]
        have hl2 : 0 ≤ lam ^ 2 - 1 := by nlinarith
        nlinarith [mul_nonneg hl2 hB]
      · rw [max_eq_left h]
        have hl2 : 0 ≤ 1 - lam ^ 2 := by nlinarith
        nlinarith [mul_nonneg hl2 hA]
    · nlinarith [mul_nonneg (sq_nonneg lam) hA]
    · constructor
      · intro h
        have h1 : lam ^ 2 * (dτ + cos θ * dφ) ^ 2 = 0 := by linarith
        have h2 : (dτ + cos θ * dφ) ^ 2 = 0 := by
          rcases mul_eq_zero.mp h1 with h3 | h3
          · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h3) hlam.ne'
          · exact h3
        exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
      · intro h
        rw [h]
        ring
  · intro lam τ h c L hlam0 hlam1 hτ0 hτ1 hL E1 E2 E3
    have hk : 0 < 1 - lam ^ 2 := by nlinarith
    have hk0 : 1 - lam ^ 2 ≠ 0 := hk.ne'
    have hm := hmain lam τ h c L E1 E2 E3
    have hL2 : L ^ 2 = π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 := by
      field_simp
      linear_combination hm
    refine ⟨?_, ?_⟩
    · rw [← hL2]
      exact (Real.sqrt_sq hL.le).symm
    · have hnn : 0 ≤ lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 :=
        mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
      have hπL : π ≤ L := le_of_sq_le hL.le (by linarith)
      have hπ := Real.pi_pos
      nlinarith
  · intro lam τ hlam hτ
    have hk : 0 < lam ^ 2 - 1 := by nlinarith
    have hπ := Real.pi_pos
    have hl2 : 0 < lam ^ 2 := by positivity
    constructor
    · rintro ⟨h, c, L, hL, E1, E2, E3⟩
      have hm := hmain lam τ h c L E1 E2 E3
      have h1 : lam ^ 2 * c ^ 2 ≤ 4 := by nlinarith [sq_nonneg h]
      have he : 2 * π - τ = (lam ^ 2 - 1) * c * L := by linarith
      have h2 : lam ^ 2 * (2 * π - τ) ^ 2 ≤ 4 * (lam ^ 2 - 1) ^ 2 * L ^ 2 := by
        rw [he]
        have hnn : 0 ≤ (lam ^ 2 - 1) ^ 2 * L ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hnn]
      have h3 : 4 * (lam ^ 2 - 1) ^ 2 * L ^ 2 =
          4 * (lam ^ 2 - 1) ^ 2 * π ^ 2 - (lam ^ 2 - 1) * lam ^ 2 * (2 * π - τ) ^ 2 := by
        linear_combination (1 - lam ^ 2) * hm
      have h4 : lam ^ 4 * (2 * π - τ) ^ 2 ≤ 4 * (lam ^ 2 - 1) ^ 2 * π ^ 2 := by
        nlinarith [h2, h3]
      have h5 : lam ^ 2 * (2 * π - τ) ≤ 2 * (lam ^ 2 - 1) * π := by
        apply le_of_sq_le (mul_nonneg (mul_nonneg zero_le_two hk.le) hπ.le)
        nlinarith [h4]
      rw [div_le_iff₀ hl2]
      nlinarith [h5]
    · intro hτ2
      have hτ3 : 2 * π ≤ τ * lam ^ 2 := by
        rw [div_le_iff₀ hl2] at hτ2
        exact hτ2
      have h5 : lam ^ 2 * (2 * π - τ) ≤ 2 * (lam ^ 2 - 1) * π := by nlinarith
      have h50 : 0 ≤ lam ^ 2 * (2 * π - τ) := mul_nonneg hl2.le (by linarith)
      have hA : lam ^ 4 * (2 * π - τ) ^ 2 ≤ 4 * (lam ^ 2 - 1) ^ 2 * π ^ 2 := by
        have := mul_self_le_mul_self h50 h5
        nlinarith
      have hB : lam ^ 2 * (lam ^ 2 * (2 * π - τ) ^ 2) < lam ^ 2 * (4 * (lam ^ 2 - 1) * π ^ 2) := by
        nlinarith [mul_pos hk (sq_pos_of_pos hπ)]
      have hC : lam ^ 2 * (2 * π - τ) ^ 2 < 4 * (lam ^ 2 - 1) * π ^ 2 :=
        lt_of_mul_lt_mul_left hB hl2.le
      obtain ⟨D, hD⟩ : ∃ D : ℝ, 4 * (lam ^ 2 - 1) * D =
          4 * (lam ^ 2 - 1) * π ^ 2 - lam ^ 2 * (2 * π - τ) ^ 2 :=
        ⟨(4 * (lam ^ 2 - 1) * π ^ 2 - lam ^ 2 * (2 * π - τ) ^ 2) / (4 * (lam ^ 2 - 1)), by
          field_simp⟩
      have hDpos : 0 < D := by
        by_contra hD0
        have := mul_nonneg hk.le (neg_nonneg.2 (not_lt.1 hD0))
        nlinarith
      obtain ⟨L, hL, hLD⟩ : ∃ L : ℝ, 0 < L ∧ L ^ 2 = D :=
        ⟨√D, Real.sqrt_pos.2 hDpos, Real.sq_sqrt hDpos.le⟩
      have hL4 : 4 * (lam ^ 2 - 1) * L ^ 2 =
          4 * (lam ^ 2 - 1) * π ^ 2 - lam ^ 2 * (2 * π - τ) ^ 2 := by
        rw [hLD]; exact hD
      obtain ⟨c, hc⟩ : ∃ c : ℝ, (lam ^ 2 - 1) * c * L = 2 * π - τ :=
        ⟨(2 * π - τ) / ((lam ^ 2 - 1) * L), by
          have hk0 : lam ^ 2 - 1 ≠ 0 := hk.ne'
          have hL0 : L ≠ 0 := hL.ne'
          field_simp⟩
      have hL4' : 4 * (lam ^ 2 - 1) ^ 2 * L ^ 2 =
          4 * (lam ^ 2 - 1) ^ 2 * π ^ 2 - (lam ^ 2 - 1) * lam ^ 2 * (2 * π - τ) ^ 2 := by
        linear_combination (lam ^ 2 - 1) * hL4
      have hE : lam ^ 2 * c ^ 2 * ((lam ^ 2 - 1) ^ 2 * L ^ 2) ≤ 4 * ((lam ^ 2 - 1) ^ 2 * L ^ 2) := by
        have e1 : lam ^ 2 * c ^ 2 * ((lam ^ 2 - 1) ^ 2 * L ^ 2) =
            lam ^ 2 * ((lam ^ 2 - 1) * c * L) ^ 2 := by ring
        rw [e1, hc]
        nlinarith [hA, hL4']
      have hc4 : lam ^ 2 * c ^ 2 ≤ 4 :=
        le_of_mul_le_mul_right hE (by positivity)
      obtain ⟨h, hh⟩ : ∃ h : ℝ, h ^ 2 = 4 - lam ^ 2 * c ^ 2 :=
        ⟨√(4 - lam ^ 2 * c ^ 2), Real.sq_sqrt (by linarith)⟩
      refine ⟨h, c, L, hL, by linarith, ?_, by linarith⟩
      apply mul_left_cancel₀ hk.ne'
      linear_combination ((lam ^ 2 - 1) * L ^ 2) * hh + hL4 +
        lam ^ 2 * ((lam ^ 2 - 1) * c * L + (2 * π - τ)) * hc
  · intro lam τ h c L hlam hτ hL E1 E2 E3
    have hk : 0 < lam ^ 2 - 1 := by nlinarith
    have hk0 : lam ^ 2 - 1 ≠ 0 := hk.ne'
    have hπ := Real.pi_pos
    have hl2 : 0 < lam ^ 2 := by positivity
    have hm := hmain lam τ h c L E1 E2 E3
    have hL2 : L ^ 2 = π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2 := by
      field_simp
      linear_combination (-1 : ℝ) * hm
    have hsec : (lam * τ / 2) ^ 2 - L ^ 2 = (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hm
    have hτpos : 0 < τ := lt_of_lt_of_le (by positivity) hτ
    have hpos : 0 < lam * τ / 2 := by positivity
    refine ⟨?_, hsec, ?_, ?_⟩
    · rw [← hL2]
      exact (Real.sqrt_sq hL.le).symm
    · apply le_of_sq_le hpos.le
      have : 0 ≤ (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      linarith
    · intro hτ2
      apply lt_of_sq_lt hpos.le
      have h1 : 2 * π < τ * lam ^ 2 := by
        rw [div_lt_iff₀ hl2] at hτ2
        exact hτ2
      have : 0 < (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by
        apply div_pos _ (by linarith)
        have : 0 < lam ^ 2 * τ - 2 * π := by linarith
        positivity
      linarith
