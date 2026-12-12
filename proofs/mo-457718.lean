import OMAStatements.S_mo_457718
import Mathlib

namespace OMA.P_mo_457718
open MeasureTheory

lemma normE (ω t : ℝ) : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
  have e : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

lemma contE (ω : ℝ) :
    Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma derivE (ω : ℝ) (hω : 0 < ω) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
        (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω.ne')
  have h1 : HasDerivAt (fun z : ℂ =>
        (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * z))
      ((Complex.I * (ω : ℂ))⁻¹ *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (Complex.I * (ω : ℂ) * 1))) (t : ℂ) :=
    (((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * (ω : ℂ))).cexp).const_mul _
  have h2 := h1.comp_ofReal
  convert h2 using 1
  rw [mul_one, mul_comm (Complex.exp _) _, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma osc (a b : ℝ) (hab : a < b) (ω : ℝ) (hω : 0 < ω) : ∀ (m : ℕ) (φ : ℝ → ℂ),
    (∀ r : ℕ, r < m → ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv^[r] φ) t) →
    (∀ r : ℕ, r ≤ m → ContinuousOn (deriv^[r] φ) (Set.Icc a b)) →
    (∀ r : ℕ, r < m → deriv^[r] φ a = 0 ∧ deriv^[r] φ b = 0) →
    ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ ≤
      ω⁻¹ ^ m * ∫ t in a..b, ‖deriv^[m] φ t‖ := by
  intro m
  induction m with
  | zero =>
    intro φ _ _ _
    rw [pow_zero, one_mul]
    have e : (fun t : ℝ => ‖deriv^[0] φ t‖) =
        fun t : ℝ => ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ := by
      funext t
      rw [norm_mul, normE, one_mul]
      rfl
    rw [e]
    exact intervalIntegral.norm_integral_le_integral_norm hab.le
  | succ m ih =>
    intro φ hd hc hv
    have hih := ih (deriv φ) (fun r hr => hd (r + 1) (by omega))
      (fun r hr => hc (r + 1) (by omega)) (fun r hr => hv (r + 1) (by omega))
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have hc0 : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω.ne')
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := φ) (u' := deriv φ)
      (v := fun s : ℝ => (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (v' := fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (a := a) (b := b)
      (fun x hx => (hd 0 (by omega) x (by rwa [huIcc] at hx)).hasDerivAt)
      (fun x _ => derivE ω hω x)
      (ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hc 1 (by omega)))
      ((contE ω).intervalIntegrable a b)
    have h0 := hv 0 (by omega)
    have ha0 : φ a = 0 := h0.1
    have hb0 : φ b = 0 := h0.2
    rw [ha0, hb0, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    have e1 : ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t =
        -((Complex.I * (ω : ℂ))⁻¹ *
          ∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv φ t) := by
      rw [← intervalIntegral.integral_const_mul]
      have e2 : (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t) =
          fun t => φ t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
        funext t
        ring
      have e3 : (fun t : ℝ => (Complex.I * (ω : ℂ))⁻¹ *
            (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv φ t)) =
          fun t => deriv φ t *
            ((Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
        funext t
        ring
      rw [e2, e3]
      exact hibp
    rw [e1, norm_neg, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hω.le, pow_succ', mul_assoc ω⁻¹ (ω⁻¹ ^ m) _]
    exact mul_le_mul_of_nonneg_left hih (inv_nonneg.2 hω.le)

end OMA.P_mo_457718

open OMA.P_mo_457718 in
/-- The real-exponential bound is monotonicity of the integral plus exp x ≥ x + 1; the oscillatory bound is m-fold integration by parts by induction, and summability follows by comparison with the series of 1/k². -/
theorem OMA.solution : type_of% @OMA.S_mo_457718.main := by
  refine ⟨?_, ?_⟩
  · intro a b ha hab φ hφ hφ0 hI
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have hA : ∀ lam : ℝ, 0 ≤ lam → Real.exp (a * Real.sqrt lam) * ∫ t in a..b, φ t ≤
        ∫ t in a..b, Real.exp (t * Real.sqrt lam) * φ t := by
      intro lam _
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hab.le
      · apply ContinuousOn.intervalIntegrable
        rw [huIcc]
        exact continuousOn_const.mul hφ
      · apply ContinuousOn.intervalIntegrable
        rw [huIcc]
        exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.mul hφ
      · intro t ht
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht.1 (Real.sqrt_nonneg _))) (hφ0 t ht)
    refine ⟨hA, ?_⟩
    intro M
    generalize hJ : ∫ t in a..b, φ t = J at hI hA
    have hs0 : 0 ≤ (|M| / J + 1) / a :=
      div_nonneg (add_nonneg (div_nonneg (abs_nonneg M) hI.le) zero_le_one) ha.le
    refine ⟨((|M| / J + 1) / a) ^ 2, sq_nonneg _, ?_⟩
    have h1 := hA _ (sq_nonneg ((|M| / J + 1) / a))
    rw [Real.sqrt_sq hs0] at h1
    have h2 : a * ((|M| / J + 1) / a) = |M| / J + 1 := by
      field_simp
    rw [h2] at h1
    have h3 := Real.add_one_le_exp (|M| / J + 1)
    have h4 : |M| / J * J = |M| := div_mul_cancel₀ _ hI.ne'
    have hp := mul_le_mul_of_nonneg_right h3 hI.le
    have h6 : (|M| / J + 1 + 1) * J = |M| + 2 * J := by
      rw [add_mul, add_mul, h4]
      ring
    rw [h6] at hp
    rw [Real.sqrt_sq hs0]
    have h5 : M ≤ |M| := le_abs_self M
    linarith
  · intro a b hab m φ hd hc hv
    have hC : ∀ ω : ℝ, 0 < ω →
        ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * φ t‖ ≤
          ω⁻¹ ^ m * ∫ t in a..b, ‖deriv^[m] φ t‖ :=
      fun ω hω => osc a b hab ω hω m φ hd hc hv
    refine ⟨hC, ?_⟩
    intro d c ω hm hc0 hω
    have hJ0 : 0 ≤ ∫ t in a..b, ‖deriv^[m] φ t‖ :=
      intervalIntegral.integral_nonneg hab.le (fun t _ => norm_nonneg _)
    generalize hJ : ∫ t in a..b, ‖deriv^[m] φ t‖ = J at hC hJ0
    rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun k : ℕ => J / c ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).2
        (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).mul_left _
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hbase
    obtain ⟨hpos, hle⟩ := hω (k + 1) (by omega)
    have hck : 0 < c * ((k + 1 : ℕ) : ℝ) := mul_pos hc0 (by positivity)
    have h1 := hC (ω (k + 1)) hpos
    have h2 : (ω (k + 1))⁻¹ ^ m ≤ ((c * ((k + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
      rw [hm, mul_comm 2 d, pow_mul, inv_pow (ω (k + 1)) d]
      exact pow_le_pow_left₀ (inv_nonneg.2 (pow_nonneg hpos.le d)) (inv_anti₀ hck hle) 2
    calc ‖∫ t in a..b, Complex.exp (Complex.I * (ω (k + 1) : ℂ) * (t : ℂ)) * φ t‖
        ≤ (ω (k + 1))⁻¹ ^ m * J := h1
      _ ≤ ((c * ((k + 1 : ℕ) : ℝ))⁻¹) ^ 2 * J := mul_le_mul_of_nonneg_right h2 hJ0
      _ = J / c ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
