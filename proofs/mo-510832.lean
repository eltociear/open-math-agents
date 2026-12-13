import OMAStatements.S_mo_510832
import Mathlib

namespace OMA.P_mo_510832

open OMA.S_mo_510832 MeasureTheory Filter Topology

theorem nrm (α γ u : ℝ) : ‖critMode α γ u‖ = Real.exp ((1 / 2 - α) * u) := by
  unfold critMode
  rw [Complex.norm_exp]
  congr 1
  simp

theorem pos_of_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIcc a b) : 0 < x := by
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

theorem subst_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℝ → E) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hG : ContinuousOn G (Set.uIcc a b)) :
    ∫ u in Real.log a..Real.log b, Real.exp u • G (Real.exp u) = ∫ x in a..b, G x := by
  have himg : Real.exp '' Set.uIcc (Real.log a) (Real.log b) ⊆ Set.uIcc a b := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.mem_uIcc] at hu ⊢
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(Real.log_le_iff_le_exp ha).mp h1, (Real.le_log_iff_exp_le hb).mp h2⟩
    · exact Or.inr ⟨(Real.log_le_iff_le_exp hb).mp h1, (Real.le_log_iff_exp_le ha).mp h2⟩
  have h := intervalIntegral.integral_deriv_smul_comp' (a := Real.log a) (b := Real.log b)
    (f := Real.exp) (f' := Real.exp) (g := G) (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn (hG.mono himg)
  rw [Real.exp_log ha, Real.exp_log hb] at h
  exact h

theorem p1a (x γ : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) / (Real.sqrt x : ℂ) =
      Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hs : (Real.sqrt x : ℂ) = Complex.exp ((Real.log x : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    push_cast
    rfl
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, hs, ← Complex.exp_sub]
  congr 1
  ring

theorem p1b (α γ : ℝ) :
    ((∀ u : ℝ, ‖critMode α γ u‖ = 1) ↔ α = 1 / 2) ∧
    ((∃ M : ℝ, ∀ u : ℝ, ‖critMode α γ u‖ ≤ M) ↔ α = 1 / 2) := by
  constructor
  · constructor
    · intro h
      have h1 := h 1
      rw [nrm, Real.exp_eq_one_iff] at h1
      linarith
    · rintro rfl u
      rw [nrm]
      simp
  · constructor
    · rintro ⟨M, hM⟩
      by_contra hne
      have hc : (1 / 2 - α) ≠ 0 := by
        intro h
        apply hne
        linarith
      have h1 := hM (M / (1 / 2 - α))
      have e : (1 / 2 - α) * (M / (1 / 2 - α)) = M := by
        rw [mul_div_assoc']
        exact mul_div_cancel_left₀ M hc
      rw [nrm, e] at h1
      have h2 := Real.add_one_le_exp M
      linarith
    · rintro rfl
      exact ⟨1, fun u => by rw [nrm]; simp⟩

theorem p2a (f : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    ∫ u in Real.log a..Real.log b, f (Real.exp u) = ∫ x in a..b, f x / x := by
  rw [← subst_exp (fun x => f x / x) a b ha hb
    (hf.div continuousOn_id (fun x hx => (pos_of_mem ha hb hx).ne'))]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [smul_eq_mul]
  have := (Real.exp_pos u).ne'
  field_simp

theorem p2b (g : ℝ → ℂ) (t a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : ContinuousOn g (Set.uIcc a b)) :
    ∫ u in Real.log a..Real.log b,
      g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) =
    ∫ x in a..b, g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) / (x : ℂ) := by
  have hcont : ContinuousOn
      (fun x : ℝ => g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) / (x : ℂ))
      (Set.uIcc a b) := by
    refine ContinuousOn.div (hg.mul ?_) Complex.continuous_ofReal.continuousOn
      (fun x hx => Complex.ofReal_ne_zero.mpr (pos_of_mem ha hb hx).ne')
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _
      (Or.inr (pos_of_mem ha hb hx).ne')).continuousWithinAt
  rw [← subst_exp _ a b ha hb hcont]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [Complex.real_smul]
  have hE : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      Complex.exp ((u : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hE, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  have hsqrt : ((Real.sqrt (Real.exp u) : ℝ) : ℂ) = Complex.exp ((u : ℂ) / 2) := by
    rw [← Real.exp_half]
    push_cast
    rfl
  have hsplit : Complex.exp ((u : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))) =
      Complex.exp (-((u : ℂ) / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hcpow, hsqrt, hsplit, div_eq_mul_inv (g (Real.exp u)), ← Complex.exp_neg]
  field_simp

theorem p2c (x γ : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (Real.log y : ℂ)))
      (Complex.I * (γ : ℂ) / (x : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have h2 := (h1.const_mul (Complex.I * (γ : ℂ))).cexp
  convert h2 using 1
  rw [Complex.ofReal_inv]
  ring

noncomputable def cc (τ γ γ' : ℝ) : ℂ :=
  Complex.exp (Complex.I * (γ : ℂ) * (τ : ℂ)) /
    (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * (γ' : ℂ)))

noncomputable def J (δ T : ℝ) : ℂ :=
  ((2 * T : ℝ) : ℂ)⁻¹ * ∫ u in (-T)..T, Complex.exp (Complex.I * (δ : ℂ) * (u : ℂ))

theorem pointwise (S : Finset ℝ) (τ u : ℝ) :
    explicitSum S (u + τ) * starRingEnd ℂ (explicitSum S u) =
      ∑ γ ∈ S, ∑ γ' ∈ S,
        cc τ γ γ' * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)) := by
  unfold explicitSum
  rw [map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro γ' _
  rw [map_div₀, ← Complex.exp_conj]
  unfold cc
  rw [div_mul_div_comm, ← Complex.exp_add, div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem autocorr_eq (S : Finset ℝ) (τ T : ℝ) :
    autocorr (explicitSum S) T τ = ∑ γ ∈ S, ∑ γ' ∈ S, cc τ γ γ' * J (γ - γ') T := by
  unfold autocorr J
  simp_rw [pointwise]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ' _
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro γ' _
      exact (by fun_prop : Continuous fun u : ℝ =>
        cc τ γ γ' * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))).intervalIntegrable _ _
  · intro γ _
    exact (continuous_finsetSum _ (fun γ' _ => by fun_prop)).intervalIntegrable _ _

theorem J_zero : Tendsto (J 0) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  unfold J
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
  have h2 : ((2 * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos two_pos hT).ne'
  rw [show T - -T = 2 * T by ring]
  exact (inv_mul_cancel₀ h2).symm

theorem J_ne (δ : ℝ) (hδ : δ ≠ 0) : Tendsto (J δ) atTop (𝓝 0) := by
  have hc : Complex.I * (δ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ)
  have hn : ∀ t : ℝ, ‖Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ))‖ = 1 := by
    intro t
    rw [Complex.norm_exp]
    simp
  have h1 : ∀ s t : ℝ, ‖Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ)) -
      Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ))‖ ≤ 2 := by
    intro s t
    calc _ ≤ ‖Complex.exp (Complex.I * (δ : ℂ) * (s : ℂ))‖ +
          ‖Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hn s, hn t]; norm_num
  have h2 : ‖Complex.I * (δ : ℂ)‖ = |δ| := by simp
  have hδ' : 0 < |δ| := abs_pos.mpr hδ
  apply squeeze_zero_norm' (a := fun T => |δ|⁻¹ * T⁻¹)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    unfold J
    rw [integral_exp_mul_complex hc, norm_mul, norm_inv, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hT), h2]
    have hT' : T ≠ 0 := hT.ne'
    have hδ'' : |δ| ≠ 0 := hδ'.ne'
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (h1 _ _) hδ'.le) (by positivity)) (le_of_eq ?_)
    field_simp
  · have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (|δ|⁻¹)
    simpa using h

theorem part3 (S : Finset ℝ) (τ : ℝ) :
    Tendsto (fun T : ℝ => autocorr (explicitSum S) T τ) atTop
      (𝓝 (∑ γ ∈ S, Complex.exp (Complex.I * (γ : ℂ) * (τ : ℂ)) /
        ((1 / 4 : ℂ) + (γ : ℂ) ^ 2))) := by
  have hJ : ∀ δ : ℝ, Tendsto (J δ) atTop (𝓝 (if δ = 0 then 1 else 0)) := by
    intro δ
    by_cases h : δ = 0
    · subst h
      simpa using J_zero
    · simpa [h] using J_ne δ h
  have hlim : Tendsto (fun T => ∑ γ ∈ S, ∑ γ' ∈ S, cc τ γ γ' * J (γ - γ') T) atTop
      (𝓝 (∑ γ ∈ S, ∑ γ' ∈ S, cc τ γ γ' * (if γ - γ' = 0 then 1 else 0))) :=
    tendsto_finsetSum _ (fun γ _ => tendsto_finsetSum _
      (fun γ' _ => (hJ (γ - γ')).const_mul _))
  have hval : ∑ γ ∈ S, ∑ γ' ∈ S, cc τ γ γ' * (if γ - γ' = 0 then (1 : ℂ) else 0) =
      ∑ γ ∈ S, Complex.exp (Complex.I * (γ : ℂ) * (τ : ℂ)) / ((1 / 4 : ℂ) + (γ : ℂ) ^ 2) := by
    apply Finset.sum_congr rfl
    intro γ hγ
    rw [Finset.sum_eq_single γ]
    · rw [sub_self, if_pos rfl, mul_one]
      unfold cc
      congr 1
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one,
        map_ofNat]
      linear_combination (-(γ : ℂ) ^ 2) * Complex.I_mul_I
    · intro γ' _ hne
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hne)), mul_zero]
    · intro h
      exact absurd hγ h
  rw [← hval]
  exact hlim.congr (fun T => (autocorr_eq S τ T).symm)

end OMA.P_mo_510832

/-- cpow/exp identities, the substitution x = exp u, and for the Cesàro limit expand the autocorrelation into a double sum of oscillatory integrals whose off-diagonal averages are O(1/T). -/
theorem OMA.solution : type_of% @OMA.S_mo_510832.main :=
  ⟨⟨OMA.P_mo_510832.p1a, OMA.P_mo_510832.p1b⟩,
    ⟨OMA.P_mo_510832.p2a, OMA.P_mo_510832.p2b, OMA.P_mo_510832.p2c⟩,
    OMA.P_mo_510832.part3⟩
