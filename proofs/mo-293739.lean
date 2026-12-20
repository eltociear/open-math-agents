import OMAStatements.S_mo_293739
import Mathlib

namespace OMA.P_mo_293739

theorem lift_isOpenMap {Y E X : Type} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
    (π : E → X) (hπ : IsLocalHomeomorph π) (h : Y → E) (hc : Continuous h)
    (ho : IsOpenMap (π ∘ h)) : IsOpenMap h := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨e, he, rfl⟩ := hπ (h y)
  have hV : IsOpen (U ∩ h ⁻¹' e.source) := hU.inter (e.open_source.preimage hc)
  have hgV : IsOpen ((e ∘ h) '' (U ∩ h ⁻¹' e.source)) := ho _ hV
  have hW : IsOpen (e.symm '' ((e ∘ h) '' (U ∩ h ⁻¹' e.source) ∩ e.target)) :=
    e.symm.isOpen_image_of_subset_source (hgV.inter e.open_target) (by
      intro z hz; exact hz.2)
  refine Filter.mem_of_superset (hW.mem_nhds ⟨e (h y), ⟨⟨y, ⟨hy, he⟩, rfl⟩, e.map_source he⟩,
    e.left_inv he⟩) ?_
  rintro _ ⟨_, ⟨⟨v, ⟨hvU, hvs⟩, rfl⟩, -⟩, rfl⟩
  exact ⟨v, hvU, (e.left_inv hvs).symm⟩

end OMA.P_mo_293739

/-- Lift fst ∘ f through the covering ℂ → ℂ/Λ (Y simply connected); the lift is open since the covering is a local homeomorphism, so its range is a nonempty clopen compact subset of ℂ, impossible. -/
theorem OMA.solution : type_of% @OMA.S_mo_293739.main := by
  intro Λ Y D _ _ _ _ _ _ hΛ f hopen hsurj
  have ho := hopen hsurj
  have hcov : IsCoveringMap (QuotientAddGroup.mk (s := Λ)) :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm Λ hΛ).isCoveringMap
  obtain ⟨d⟩ := ‹Nonempty D›
  obtain ⟨y0, -⟩ := hsurj ((0 : ℂ), d)
  let g : C(Y, ℂ ⧸ Λ) := ⟨Prod.fst ∘ f, continuous_fst.comp f.continuous⟩
  obtain ⟨e0, he0⟩ := QuotientAddGroup.mk_surjective (g y0)
  obtain ⟨F, -, hF⟩ := (hcov.existsUnique_continuousMap_lifts g y0 e0 he0).exists
  have hFo : IsOpenMap F :=
    OMA.P_mo_293739.lift_isOpenMap _ hcov.isLocalHomeomorph F F.continuous (by
      rw [hF]; exact ho)
  have hcl : IsClopen (Set.range F) :=
    ⟨(isCompact_range F.continuous).isClosed, hFo.isOpen_range⟩
  have huniv := hcl.eq_univ ⟨F y0, y0, rfl⟩
  have hc : IsCompact (Set.univ : Set ℂ) := huniv ▸ isCompact_range F.continuous
  exact noncompact_univ ℂ hc
