import OMAStatements.S_mo_294598
import Mathlib

open MeasureTheory in
/-- Integrating t(ρ' + c/t)² ≥ 0 with c = 1/log(U₁/U₀) gives the bound; equality forces this continuous nonnegative integrand to vanish, i.e. ρ' = -c/t, which integrates to the logarithmic profile, and conversely. -/
theorem OMA.solution : type_of% @OMA.S_mo_294598.main := by
  intro U₀ U₁ ρ ρ' h0 h01 hρ0 hρ1 hd hc
  have h1 : 0 < U₁ := h0.trans h01
  have hle : U₀ ≤ U₁ := h01.le
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (U₁ / U₀) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by rw [one_lt_div h0]; exact h01)
  have hLne : L ≠ 0 := hL.ne'
  have e3 : L = Real.log U₁ - Real.log U₀ := by
    rw [hLdef]; exact Real.log_div h1.ne' h0.ne'
  have huIcc : Set.uIcc U₀ U₁ = Set.Icc U₀ U₁ := Set.uIcc_of_le hle
  have hpos : ∀ t ∈ Set.Icc U₀ U₁, 0 < t := fun t ht => h0.trans_le ht.1
  have hc1 : ContinuousOn (fun t => t * (ρ' t) ^ 2) (Set.Icc U₀ U₁) :=
    continuousOn_id.mul (hc.pow 2)
  have hc3 : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc U₀ U₁) :=
    continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')
  have i1 : IntervalIntegrable (fun t => t * (ρ' t) ^ 2) volume U₀ U₁ :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hc1)
  have i2 : IntervalIntegrable ρ' volume U₀ U₁ :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hc)
  have i3 : IntervalIntegrable (fun t : ℝ => 1 / t) volume U₀ U₁ :=
    ContinuousOn.intervalIntegrable (by rw [huIcc]; exact hc3)
  have hA : ∫ t in U₀..U₁, ρ' t = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by rw [← huIcc]; exact hx)) i2, hρ0, hρ1]
    norm_num
  have hB : ∫ t in U₀..U₁, (1 : ℝ) / t = L := by
    rw [hLdef]; exact integral_one_div_of_pos h0 h1
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ t, G t =
      t * (ρ' t) ^ 2 + (2 / L) * ρ' t + (1 / L) ^ 2 * (1 / t) := ⟨_, fun t => rfl⟩
  have hGeq : ∀ t ∈ Set.Icc U₀ U₁, G t = t * (ρ' t + (1 / L) / t) ^ 2 := by
    intro t ht
    have := (hpos t ht).ne'
    rw [hG]
    field_simp
    ring
  have hGnn : ∀ t ∈ Set.Icc U₀ U₁, 0 ≤ G t := fun t ht => by
    rw [hGeq t ht]; exact mul_nonneg (hpos t ht).le (sq_nonneg _)
  have hGint : ∫ t in U₀..U₁, G t = (∫ t in U₀..U₁, t * (ρ' t) ^ 2) - 1 / L := by
    simp only [hG]
    rw [intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_add i1 (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hA, hB]
    field_simp
    ring
  have hGc : ContinuousOn G (Set.Icc U₀ U₁) := by
    have : G = fun t => t * (ρ' t) ^ 2 + (2 / L) * ρ' t + (1 / L) ^ 2 * (1 / t) := funext hG
    rw [this]
    exact (hc1.add (continuousOn_const.mul hc)).add (continuousOn_const.mul hc3)
  refine ⟨?_, ?_, ?_⟩
  · have := intervalIntegral.integral_nonneg (μ := volume) hle hGnn
    rw [hGint] at this
    linarith
  · intro hI t ht
    have hG0 : ∫ t in U₀..U₁, G t = 0 := by rw [hGint, hI]; ring
    have hGio : IntegrableOn G (Set.Icc U₀ U₁) := hGc.integrableOn_Icc
    have hG0' : ∫ t in Set.Icc U₀ U₁, G t = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
      exact hG0
    have hae : G =ᵐ[volume.restrict (Set.Icc U₀ U₁)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hGnn)) hGio).1 hG0'
    have hEq : Set.EqOn G 0 (Set.Icc U₀ U₁) :=
      Measure.eqOn_Icc_of_ae_eq volume h01.ne hae hGc continuousOn_const
    have hρ' : ∀ s ∈ Set.Icc U₀ U₁, ρ' s = -(1 / L) * (1 / s) := by
      intro s hs
      have e := hEq hs
      rw [hGeq s hs] at e
      have hs0 := (hpos s hs).ne'
      have h2 : ρ' s + (1 / L) / s = 0 := by
        rcases mul_eq_zero.1 e with h | h
        · exact absurd h hs0
        · exact (pow_eq_zero_iff two_ne_zero).1 h
      have h3 : ρ' s = -((1 / L) / s) := by linarith
      rw [h3]; ring
    have hsub : Set.uIcc U₀ t ⊆ Set.Icc U₀ U₁ := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have i2t : IntervalIntegrable ρ' volume U₀ t :=
      ContinuousOn.intervalIntegrable (hc.mono hsub)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub hx)) i2t
    have hcong : ∫ s in U₀..t, ρ' s = ∫ s in U₀..t, -(1 / L) * (1 / s) :=
      intervalIntegral.integral_congr (fun s hs => hρ' s (hsub hs))
    rw [hcong, intervalIntegral.integral_const_mul, integral_one_div_of_pos h0 (hpos t ht),
      hρ0, Real.log_div (hpos t ht).ne' h0.ne'] at hFTC
    rw [Real.log_div h1.ne' (hpos t ht).ne']
    have e3' : Real.log U₁ = L + Real.log U₀ := by linarith
    have h4 : ρ t = 1 - (1 / L) * (Real.log t - Real.log U₀) := by linarith
    rw [h4, e3']
    field_simp
    ring
  · intro hρ
    have hG0 : ∫ t in U₀..U₁, G t = 0 := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
      have hz : Set.EqOn G (fun _ => (0 : ℝ)) (Set.Ioo U₀ U₁) := by
        intro t ht
        have htI : t ∈ Set.Icc U₀ U₁ := Set.Ioo_subset_Icc_self ht
        have ht0 := hpos t htI
        have hev : ρ =ᶠ[nhds t] fun s => Real.log (U₁ / s) / L := by
          filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hρ s hs
        have e : (fun s : ℝ => Real.log (U₁ / s) / L) =ᶠ[nhds t]
            fun s => (Real.log U₁ - Real.log s) / L := by
          filter_upwards [Ioi_mem_nhds ht0] with s hs
          rw [Real.log_div h1.ne' (ne_of_gt hs)]
        have hd1 : HasDerivAt (fun s : ℝ => (Real.log U₁ - Real.log s) / L) (-(t⁻¹) / L) t :=
          ((Real.hasDerivAt_log ht0.ne').const_sub (Real.log U₁)).div_const L
        have hu : ρ' t = -(t⁻¹) / L :=
          (hd t htI).unique ((hd1.congr_of_eventuallyEq e).congr_of_eventuallyEq hev)
        have h5 : -(t⁻¹) / L + (1 / L) / t = 0 := by ring
        show G t = 0
        rw [hGeq t htI, hu, h5]
        simp
      rw [setIntegral_congr_fun measurableSet_Ioo hz]
      simp
    rw [hGint] at hG0
    linarith
