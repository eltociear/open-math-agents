import OMAStatements.S_mo_407624
import Mathlib

/-- triangle inequality, `‖x ^ ρ‖ = x ^ Re ρ ≤ x * exp (-κ log x)` by monotonicity of `θ`, `φ`, and `log T ≤ log x` -/
theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T ψ c₀ C₁ C₂ θ φ Z hT hTx hc hC1 hC2 hθpos hθmono hφpos hφmono hZ hexp hrec
  have hx1 : 1 ≤ x := hT.trans hTx
  have hx0 : 0 < x := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c₀ * θ (2 * T + 1) / φ (2 * T + 1) := ⟨_, rfl⟩
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlogTx : Real.log T ≤ Real.log x := Real.log_le_log (by linarith) hTx
  have hE : 0 ≤ x * Real.exp (-κ * Real.log x) := mul_nonneg hx0.le (Real.exp_pos _).le
  have hterm : ∀ ρ ∈ Z, ‖(x : ℂ) ^ ρ / ρ‖ ≤ x * Real.exp (-κ * Real.log x) * ‖ρ‖⁻¹ := by
    intro ρ hρ
    obtain ⟨him, hre⟩ := hZ ρ hρ
    have h0 : 0 ≤ |ρ.im| := abs_nonneg _
    have hu : 0 ≤ 2 * |ρ.im| + 1 := by linarith
    have huv : 2 * |ρ.im| + 1 ≤ 2 * T + 1 := by linarith
    have hκle : κ ≤ c₀ * θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1) := by
      rw [hκ, div_le_div_iff₀ (hφpos _ (by linarith)) (hφpos _ hu)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hθmono _ _ hu huv) hc.le)
        (hφmono _ _ hu huv) (hφpos _ hu).le (mul_nonneg hc.le (hθpos _ hu).le)
    have hre' : ρ.re ≤ 1 - κ := by linarith
    have hpow : x ^ ρ.re ≤ x * Real.exp (-κ * Real.log x) := by
      calc x ^ ρ.re ≤ x ^ (1 - κ) := Real.rpow_le_rpow_of_exponent_le hx1 hre'
        _ = x * Real.exp (-κ * Real.log x) := by
          rw [Real.rpow_def_of_pos hx0,
            show Real.log x * (1 - κ) = Real.log x + -κ * Real.log x by ring,
            Real.exp_add, Real.exp_log hx0]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (norm_nonneg _))
  have hsum : ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ ≤
      C₂ * x * (Real.log x) ^ 2 * Real.exp (-κ * Real.log x) := by
    calc ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ ≤ ∑ ρ ∈ Z, ‖(x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, x * Real.exp (-κ * Real.log x) * ‖ρ‖⁻¹ := Finset.sum_le_sum hterm
      _ = x * Real.exp (-κ * Real.log x) * ∑ ρ ∈ Z, ‖ρ‖⁻¹ := by rw [Finset.mul_sum]
      _ ≤ x * Real.exp (-κ * Real.log x) * (C₂ * (Real.log x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (hrec.trans ?_) hE
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogT hlogTx 2) hC2
      _ = C₂ * x * (Real.log x) ^ 2 * Real.exp (-κ * Real.log x) := by ring
  have hfin : |ψ - x| = ‖((ψ : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ) -
      ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ := by
    rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hgoal : Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) =
      Real.exp (-κ * Real.log x) := by
    congr 1
    rw [hκ]
    ring
  rw [hfin, hgoal]
  calc ‖((ψ : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ) - ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖
      ≤ ‖(ψ : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ + ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ :=
        norm_sub_le _ _
    _ ≤ C₂ * x * (Real.log x) ^ 2 * Real.exp (-κ * Real.log x) + C₁ * x * Real.log x / T := by
        linarith
