import OMAStatements.S_mo_509695
/-- Period `0` extends by `g = 0`; period `z` gives `t ↦ t⁻¹`, unbounded near `0`, so it cannot
agree near `0` with a function continuous at `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_509695.main := by
  refine ⟨⟨fun z => z, differentiable_id⟩, ⟨fun _ => 0, differentiable_const _⟩,
    fun z => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨g, hg, heq⟩
    have hc : Filter.Tendsto (fun t => ‖g t‖) (nhdsWithin 0 {0}ᶜ) (nhds ‖g 0‖) :=
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm
    have hinf : Filter.Tendsto (fun t : ℂ => ‖t⁻¹‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop :=
      tendsto_norm_inv_nhdsNE_zero_atTop
    have hinf' : Filter.Tendsto (fun t => ‖g t‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
      refine hinf.congr' ?_
      filter_upwards [heq] with t ht
      rw [ht]
    exact not_tendsto_atTop_of_tendsto_nhds hc hinf'
  · exact ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun _ => rfl⟩
