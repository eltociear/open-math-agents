import OMAStatements.S_mo_362570

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- Take b = σ = 0 and X x t ω = x + 1[W 1 ω = x]: each X x is a version of the constant solution (the event is null as W 1 is Gaussian, hence F 0-measurable by completeness), but x ↦ X x t ω is discontinuous at x = W 1 ω for every ω. -/
theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P _ F W hcomp _ hW hall
  classical
  have hnull : ∀ x : ℝ, P {ω | W 1 ω = x} = 0 := by
    intro x
    have hlaw := hW.1.toIsPreBrownianReal.hasLaw_eval 1
    have h1 : P (W 1 ⁻¹' {x}) = (gaussianReal 0 1) {x} := by
      rw [← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton x)]
    have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
      nullSingletonClass_gaussianReal one_ne_zero
    rw [measure_singleton] at h1
    exact h1
  have hsol : OMA.S_mo_362570.Solves P F W (fun _ => 0) (fun _ => 0)
      (fun x _ ω => x + if W 1 ω = x then 1 else 0) := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hms : MeasurableSet[F t] {ω | W 1 ω = x} :=
        F.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ (hcomp _ (hnull x))
      exact measurable_const.add (Measurable.ite hms measurable_const measurable_const)
    · exact Eventually.of_forall fun ω => continuous_const
    · refine ⟨fun _ _ => 0, fun t => measurable_const,
        Eventually.of_forall fun ω => continuous_const, ?_, ?_⟩
      · intro t ε hε
        simp [OMA.S_mo_362570.itoSum, hε.not_ge]
      · have : ∀ᵐ ω ∂P, ω ∉ {ω | W 1 ω = x} := measure_eq_zero_iff_ae_notMem.mp (hnull x)
        filter_upwards [this] with ω hω t
        have : ¬ W 1 ω = x := hω
        simp [this]
  obtain ⟨N, hN0, hN⟩ := hall (fun _ => 0) (fun _ => 0)
    (fun x _ ω => x + if W 1 ω = x then 1 else 0)
    (differentiable_const _) (differentiable_const _)
    ⟨0, LipschitzWith.const _⟩ ⟨0, LipschitzWith.const _⟩ hsol
  have hne : ∃ ω, ω ∉ N := by
    by_contra hcon
    have : N = Set.univ := Set.eq_univ_of_forall fun ω => by_contra fun h => hcon ⟨ω, h⟩
    rw [this, measure_univ] at hN0
    exact one_ne_zero hN0
  obtain ⟨ω, hω⟩ := hne
  have hd := hN ω hω 0
  have hc : ContinuousAt (fun x : ℝ => x + if W 1 ω = x then (1 : ℝ) else 0) (W 1 ω) :=
    hd.continuous.continuousAt
  have h1 : Tendsto (fun x : ℝ => x + if W 1 ω = x then (1 : ℝ) else 0) (𝓝[≠] (W 1 ω))
      (𝓝 (W 1 ω + 1)) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {W 1 ω}ᶜ))
    simpa using this
  have h2 : Tendsto (fun x : ℝ => x + if W 1 ω = x then (1 : ℝ) else 0) (𝓝[≠] (W 1 ω))
      (𝓝 (W 1 ω)) := by
    have h3 : Tendsto (fun x : ℝ => x) (𝓝[≠] (W 1 ω)) (𝓝 (W 1 ω)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : W 1 ω ≠ x := fun h => hx h.symm
    simp [this]
  have := tendsto_nhds_unique h1 h2
  linarith
