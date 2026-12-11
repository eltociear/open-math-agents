import OMAStatements.S_mo_352924
import Mathlib


namespace OMA.Sol352924
open OMA.S_mo_352924 Classical

lemma ray_face {n : ℕ} (σ : Cone n) (hσ : ∀ v ∈ σ, -v ∈ σ → v = 0) (T : Finset (Fin n → ℝ))
    (hT : PointedCone.hull ℝ (T : Set (Fin n → ℝ)) = σ) (g : Fin n → ℝ) (hg : g ∈ T)
    (hmin : g ∉ PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ))) :
    (PointedCone.hull ℝ {g}).IsFaceOf σ := by
  have hgσ : g ∈ σ := hT ▸ Submodule.subset_span (Finset.mem_coe.mpr hg)
  have hσ'le : PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ)) ≤ σ :=
    hT ▸ Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset g T))
  have hTins : ((T : Set (Fin n → ℝ))) = insert g ((T.erase g : Finset _) : Set _) := by
    rw [Finset.coe_erase, Set.insert_diff_singleton, Set.insert_eq_of_mem (Finset.mem_coe.mpr hg)]
  constructor
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hgσ
  · intro x y a hx hy ha hxy
    rw [← hT, hTins] at hx hy
    obtain ⟨l, x', hx', rfl⟩ := Submodule.mem_span_insert.mp hx
    obtain ⟨m, y', hy', rfl⟩ := Submodule.mem_span_insert.mp hy
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxy
    have hax' : a • x' ∈ PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ)) := by
      have := Submodule.smul_mem _ (⟨a, ha.le⟩ : {c : ℝ // 0 ≤ c}) hx'
      simpa using this
    have hs' : a • x' + y' ∈ PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ)) :=
      Submodule.add_mem _ hax' hy'
    simp only [← Nonneg.coe_smul] at ht
    have hc : a • x' + y' = ((t : ℝ) - a * l - m) • g := by
      linear_combination (norm := module) (-1 : ℝ) • ht
    rcases lt_trichotomy ((t : ℝ) - a * l - m) 0 with hneg | hzero | hpos
    · exfalso
      have hng : -g = (-((t : ℝ) - a * l - m))⁻¹ • (a • x' + y') := by
        rw [hc, smul_smul]
        have : (-((t : ℝ) - a * l - m))⁻¹ * ((t : ℝ) - a * l - m) = -1 := by
          field_simp [hneg.ne]
        rw [this, neg_one_smul]
      have hm : -g ∈ PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ)) := by
        rw [hng]
        have := Submodule.smul_mem _
          (⟨(-((t : ℝ) - a * l - m))⁻¹, inv_nonneg.mpr (by linarith)⟩ : {c : ℝ // 0 ≤ c}) hs'
        simpa using this
      have g0 := hσ g hgσ (hσ'le hm)
      apply hmin; rw [g0]; exact zero_mem _
    · rw [hzero, zero_smul] at hc
      have hy'eq : y' = -(a • x') := by rw [← sub_eq_zero]; rw [← hc]; abel
      have h0 : a • x' = 0 := hσ _ (hσ'le hax') (hy'eq ▸ hσ'le hy')
      have hx0 : x' = 0 := (smul_eq_zero.mp h0).resolve_left ha.ne'
      rw [hx0, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g)
    · exfalso
      have hg' : g = (((t : ℝ) - a * l - m))⁻¹ • (a • x' + y') := by
        rw [hc, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      have := Submodule.smul_mem _
        (⟨(((t : ℝ) - a * l - m))⁻¹, inv_nonneg.mpr hpos.le⟩ : {c : ℝ // 0 ≤ c}) hs'
      simp only [Nonneg.mk_smul] at this
      rw [← hg'] at this
      exact hmin this

end OMA.Sol352924

open OMA.Sol352924 OMA.S_mo_352924 Classical in
/-- Pick an irredundant generating subset of the cone; each generator spans a face (pointedness),
hence a fan ray, and only the cone itself contains all of them. -/
theorem OMA.solution : type_of% @OMA.S_mo_352924.main := by
  intro n fan σ hlc
  obtain ⟨hσmem, v, hv0, hvσ, -⟩ := hlc
  obtain ⟨gens, hgens⟩ := fan.integral_generators σ hσmem
  have hS : PointedCone.hull ℝ ((gens.image latticeVector : Finset _) : Set (Fin n → ℝ)) = σ := by
    rw [hgens, Finset.coe_image]
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image
    ((gens.image latticeVector).powerset.filter
      (fun T : Finset (Fin n → ℝ) => PointedCone.hull ℝ (↑T : Set (Fin n → ℝ)) = σ)) Finset.card
    ⟨gens.image latticeVector, by
      simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_refl _, hS⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hTmem hTmin
  have hirr : ∀ g ∈ T, g ∉ PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ)) := by
    intro g hg hmem
    have hTins : ((T : Set (Fin n → ℝ))) = insert g ((T.erase g : Finset _) : Set _) := by
      rw [Finset.coe_erase, Set.insert_diff_singleton,
        Set.insert_eq_of_mem (Finset.mem_coe.mpr hg)]
    have h1 : PointedCone.hull ℝ ((T.erase g : Finset _) : Set (Fin n → ℝ)) = σ := by
      rw [← hTmem.2, hTins]
      exact (Submodule.span_insert_eq_span hmem).symm
    have h2 := hTmin (T.erase g) ⟨(Finset.erase_subset g T).trans hTmem.1, h1⟩
    have h3 := Finset.card_erase_lt_of_mem hg
    omega
  refine ⟨T.image (fun g => PointedCone.hull ℝ {g}), ?_, ?_, ?_⟩
  · by_contra hne
    rw [Finset.image_nonempty, Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hb : σ = ⊥ := by rw [← hTmem.2]; simp
    rw [hb] at hvσ
    apply hv0
    funext i
    have := congrFun ((Submodule.mem_bot _).mp hvσ) i
    simpa [latticeVector] using this
  · intro ρ hρ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hρ
    refine ⟨fan.faces_mem hσmem (ray_face σ (fan.strongly_convex σ hσmem) T hTmem.2 g hg
      (hirr g hg)), g, ?_, rfl⟩
    intro h0
    apply hirr g hg
    rw [h0]; exact zero_mem _
  · refine ⟨hσmem, ?_, ?_⟩
    · intro ρ hρ
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hρ
      rw [← hTmem.2]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hg))
    · intro τ hτ hτσ hall
      apply le_antisymm hτσ
      rw [← hTmem.2, Submodule.span_le]
      intro g hg
      exact hall _ (Finset.mem_image_of_mem _ hg) (Submodule.subset_span (Set.mem_singleton g))
