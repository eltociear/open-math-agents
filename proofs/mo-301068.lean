import OMAStatements.S_mo_301068
open MeasureTheory Filter Topology

namespace OMA.P_mo_301068

theorem closed {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    IsClosed (OMA.S_mo_301068.mulGraph μ f) := by
  apply IsSeqClosed.isClosed
  intro x p hx hlim
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨ns, hns, hae1⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2' : Tendsto (fun n => (x (ns n)).2) atTop (𝓝 p.2) := h2.comp hns.tendsto_atTop
  obtain ⟨ms, hms, hae2⟩ := (tendstoInMeasure_of_tendsto_Lp h2').exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂μ, ∀ n, (x n).2 ω = f ω * (x n).1 ω := ae_all_iff.2 (fun n => hx n)
  show ∀ᵐ ω ∂μ, p.2 ω = f ω * p.1 ω
  filter_upwards [hae1, hae2, hall] with ω h1ω h2ω hω
  have h3 : Tendsto (fun i => (x (ns (ms i))).1 ω) atTop (𝓝 (p.1 ω)) :=
    h1ω.comp hms.tendsto_atTop
  have h4 : Tendsto (fun i => (x (ns (ms i))).2 ω) atTop (𝓝 (f ω * p.1 ω)) := by
    simp only [hω]; exact h3.const_mul (f ω)
  exact tendsto_nhds_unique h2ω h4

theorem nonempty {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    (OMA.S_mo_301068.mulGraph μ f).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  show ∀ᵐ ω ∂μ, (0 : Lp ℂ 2 μ) ω = f ω * (0 : Lp ℂ 2 μ) ω
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ω hω
  erw [hω]
  simp

end OMA.P_mo_301068

/-- Graphs are closed (a.e. subsequences). Forward: transport a Hilbert basis by U, an isometry carrying graph to graph. Backward: U = b.repr⁻¹ ∘ e.repr matches the infDist table on the dense set of finite pairs, hence everywhere by continuity, and closed sets are zero sets of infDist. -/
theorem OMA.solution : type_of% @OMA.S_mo_301068.main := by
  intro X Y _ _ μ ν f g hf hg
  have hGf := OMA.P_mo_301068.closed μ f
  have hGg := OMA.P_mo_301068.closed ν g
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
    let b : HilbertBasis w ℂ (Lp ℂ 2 ν) := ⟨U.symm.trans e.repr⟩
    have hb : ∀ i, b i = U (e i) := fun i => rfl
    refine ⟨w, e, b, fun s a c => ?_⟩
    let Φ : Lp ℂ 2 μ × Lp ℂ 2 μ → Lp ℂ 2 ν × Lp ℂ 2 ν := Prod.map U U
    have hΦ : Isometry Φ := U.isometry.prodMap U.isometry
    have himg : Φ '' OMA.S_mo_301068.mulGraph μ f = OMA.S_mo_301068.mulGraph ν g := by
      ext q; constructor
      · rintro ⟨r, hr, rfl⟩; exact (hU r.1 r.2).1 hr
      · intro hq
        refine ⟨(U.symm q.1, U.symm q.2), ?_, ?_⟩
        · apply (hU _ _).2; simpa using hq
        · simp [Φ]
    have hsum : ∀ d : w → ℂ, ∑ i ∈ s, d i • b i = U (∑ i ∈ s, d i • e i) := by
      intro d; simp [hb, map_sum, map_smul]
    rw [hsum, hsum, ← himg]
    exact (Metric.infDist_image hΦ).symm
  · rintro ⟨ι, e, b, h⟩
    classical
    let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := e.repr.trans b.repr.symm
    have hU : ∀ i, U (e i) = b i := by
      intro i
      simp [U, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
    refine ⟨U, fun u v => ?_⟩
    let Φ : Lp ℂ 2 μ × Lp ℂ 2 μ → Lp ℂ 2 ν × Lp ℂ 2 ν := Prod.map U U
    have hcont : Continuous fun p => Metric.infDist (Φ p) (OMA.S_mo_301068.mulGraph ν g) :=
      (Metric.continuous_infDist_pt _).comp (U.continuous.prodMap U.continuous)
    have hcont2 : Continuous fun p => Metric.infDist p (OMA.S_mo_301068.mulGraph μ f) :=
      Metric.continuous_infDist_pt _
    let D : Set (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
      {p | ∃ (s : Finset ι) (a c : ι → ℂ), p = (∑ i ∈ s, a i • e i, ∑ i ∈ s, c i • e i)}
    let S : Set (Lp ℂ 2 μ) := (Submodule.span ℂ (Set.range e) : Set (Lp ℂ 2 μ))
    have hS : Dense S := Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span
    have hSD : S ×ˢ S ⊆ D := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨cx, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
      obtain ⟨cy, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
      refine ⟨cx.support ∪ cy.support, cx, cy, ?_⟩
      rw [Finsupp.sum_of_support_subset cx Finset.subset_union_left _ (by simp),
        Finsupp.sum_of_support_subset cy Finset.subset_union_right _ (by simp)]
    have hD : Dense D := (hS.prod hS).mono hSD
    have heqOn : Set.EqOn (fun p => Metric.infDist (Φ p) (OMA.S_mo_301068.mulGraph ν g))
        (fun p => Metric.infDist p (OMA.S_mo_301068.mulGraph μ f)) D := by
      rintro p ⟨s, a, c, rfl⟩
      have hΦp : Φ (∑ i ∈ s, a i • e i, ∑ i ∈ s, c i • e i) =
          (∑ i ∈ s, a i • b i, ∑ i ∈ s, c i • b i) := by
        simp [Φ, map_sum, map_smul, hU]
      simp only
      rw [hΦp]
      exact (h s a c).symm
    have heq := Continuous.ext_on hD hcont hcont2 heqOn
    have hp := congrFun heq (u, v)
    rw [hGf.mem_iff_infDist_zero (OMA.P_mo_301068.nonempty μ f),
      hGg.mem_iff_infDist_zero (OMA.P_mo_301068.nonempty ν g)]
    exact ⟨fun h0 => by rw [← h0]; exact hp, fun h0 => by rw [← h0]; exact hp.symm⟩
