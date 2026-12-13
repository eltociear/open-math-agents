import OMAStatements.S_mo_423301
import Mathlib

/-- Write p(t,x) - ρ(x) as the time integral of ∂ₜp, swap the two integrals by Fubini on the compact rectangle, and integrate by parts in x (twice for the diffusion term, once for the drift term), all boundary terms vanishing. -/
theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p p_t b σ q_x q_xx bp_x ρ f f' f'' hR ht hf0 hf hf' hcf' hcf'' hpt hq hqx hbp
    hcqx hcqxx hcbp hcpt hpde hp0 hbd
  have hIR : Set.uIcc (0 : ℝ) R = Set.Icc 0 R := Set.uIcc_of_le hR
  have hIt : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hcf : ContinuousOn f (Set.Icc 0 R) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hII : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 R) →
      IntervalIntegrable g MeasureTheory.volume 0 R := by
    intro g hg
    apply ContinuousOn.intervalIntegrable
    rw [hIR]
    exact hg
  have step3 : ∀ s ∈ Set.Icc (0 : ℝ) t, ∫ x in (0 : ℝ)..R, f x * p_t s x =
      ∫ x in (0 : ℝ)..R, (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x := by
    intro s hs
    obtain ⟨hps0, hpsR, hqR⟩ := hbd s hs
    have hcq : ContinuousOn (fun y => (σ s y) ^ 2 * p s y) (Set.Icc 0 R) :=
      fun x hx => (hq s hs x hx).continuousAt.continuousWithinAt
    have hcb : ContinuousOn (fun y => b s y * p s y) (Set.Icc 0 R) :=
      fun x hx => (hbp s hs x hx).continuousAt.continuousWithinAt
    have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f) (u' := f') (v := q_x s) (v' := q_xx s) (a := 0) (b := R)
      (fun x hx => hf x (by rwa [hIR] at hx)) (fun x hx => hqx s hs x (by rwa [hIR] at hx))
      (hII _ hcf') (hII _ (hcqxx s hs))
    have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f') (u' := f'') (v := fun y => (σ s y) ^ 2 * p s y) (v' := q_x s) (a := 0) (b := R)
      (fun x hx => hf' x (by rwa [hIR] at hx)) (fun x hx => hq s hs x (by rwa [hIR] at hx))
      (hII _ hcf'') (hII _ (hcqx s hs))
    have ibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := f) (u' := f') (v := fun y => b s y * p s y) (v' := bp_x s) (a := 0) (b := R)
      (fun x hx => hf x (by rwa [hIR] at hx)) (fun x hx => hbp s hs x (by rwa [hIR] at hx))
      (hII _ hcf') (hII _ (hcbp s hs))
    simp only [hf0, hqR, hps0, hpsR, mul_zero, zero_mul, sub_zero, zero_sub] at ibp1 ibp2 ibp3
    have e1 : ∫ x in (0 : ℝ)..R, f x * p_t s x =
        ∫ x in (0 : ℝ)..R, ((1 / 2 : ℝ) * (f x * q_xx s x) - f x * bp_x s x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [hIR] at hx
      show f x * p_t s x = (1 / 2 : ℝ) * (f x * q_xx s x) - f x * bp_x s x
      rw [hpde s hs x hx]
      ring
    have e2 : ∫ x in (0 : ℝ)..R, (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x =
        ∫ x in (0 : ℝ)..R, ((1 / 2 : ℝ) * (f'' x * ((σ s x) ^ 2 * p s x)) +
          f' x * (b s x * p s x)) := by
      congr 1
      funext x
      ring
    rw [e1, e2, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp1, ibp2, ibp3]
    · ring
    · exact (hII _ (hcf''.mul hcq)).const_mul _
    · exact hII _ (hcf'.mul hcb)
    · exact (hII _ (hcf.mul (hcqxx s hs))).const_mul _
    · exact hII _ (hcf.mul (hcbp s hs))
  have hptcont : ∀ x ∈ Set.Icc (0 : ℝ) R, ContinuousOn (fun s => p_t s x) (Set.Icc 0 t) := by
    intro x hx
    have h1 : ContinuousOn (fun s : ℝ => (s, x)) (Set.Icc 0 t) :=
      (Continuous.prodMk continuous_id continuous_const).continuousOn
    exact hcpt.comp h1 (fun s hs => Set.mk_mem_prod hs hx)
  have step1 : ∫ x in (0 : ℝ)..R, f x * (p t x - ρ x) =
      ∫ x in (0 : ℝ)..R, ∫ s in (0 : ℝ)..t, f x * p_t s x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [hIR] at hx
    show f x * (p t x - ρ x) = ∫ s in (0 : ℝ)..t, f x * p_t s x
    rw [intervalIntegral.integral_const_mul, ← hp0 x hx]
    congr 1
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => p r x)
      (f' := fun s => p_t s x) (fun s hs => hpt s (by rwa [hIt] at hs) x hx) ?_).symm
    apply ContinuousOn.intervalIntegrable
    rw [hIt]
    exact hptcont x hx
  have hint : MeasureTheory.IntegrableOn (Function.uncurry (fun x s => f x * p_t s x))
      (Set.uIoc 0 R ×ˢ Set.uIoc 0 t) := by
    have hc : ContinuousOn (Function.uncurry (fun x s => f x * p_t s x))
        (Set.Icc 0 R ×ˢ Set.Icc 0 t) := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => f z.1) (Set.Icc 0 R ×ˢ Set.Icc 0 t) :=
        hcf.comp continuous_fst.continuousOn (fun z hz => hz.1)
      have h2 : ContinuousOn (fun z : ℝ × ℝ => p_t z.2 z.1) (Set.Icc 0 R ×ˢ Set.Icc 0 t) :=
        hcpt.comp continuous_swap.continuousOn (fun z hz => Set.mk_mem_prod hz.2 hz.1)
      exact h1.mul h2
    have hi := hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (μ := MeasureTheory.volume)
    refine hi.mono_set (Set.prod_mono ?_ ?_)
    · rw [Set.uIoc_of_le hR]
      exact Set.Ioc_subset_Icc_self
    · rw [Set.uIoc_of_le ht]
      exact Set.Ioc_subset_Icc_self
  have step2 := MeasureTheory.intervalIntegral_intervalIntegral_swap hint
  refine step1.trans (step2.trans ?_)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [hIt] at hs
  exact step3 s hs
