import OMAStatements.S_mo_212092
/-- Free locus is open via chart fibres (support of a finite module is closed, Nakayama, Orzech); good is the complement of the image of a closed set under the proper map; V is the image under the flat lfp (open) map. -/
theorem OMA.solution : type_of% @OMA.S_mo_212092.main := by
  intro Y T M p q _ _ _ _ R F _ _ _ _ _ _ I U A N _ _ _ _ ρ g hinj hρ hchart hres
  intro free good
  have hfree : IsOpen free := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨e⟩ := hy
    obtain ⟨i, hyU, hgi⟩ := hchart y e.toLinearMap
    let S : Set (PrimeSpectrum (A i)) := (Module.support (A i) (N i))ᶜ
    have hS : IsOpen S := by
      simp only [S, isOpen_compl_iff, Module.support_eq_zeroLocus]
      exact PrimeSpectrum.isClosed_zeroLocus _
    -- fibre criterion
    have hcrit : ∀ z : U i, ρ i z ∈ S ↔ Subsingleton (F z.val ⧸ LinearMap.range (g i z)) := by
      intro z
      obtain ⟨φ⟩ := hres i z
      simp only [S, Set.mem_compl_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
        not_nontrivial_iff_subsingleton]
      rw [φ.subsingleton_congr, IsLocalRing.subsingleton_tensorProduct]
    refine ⟨Subtype.val '' (ρ i ⁻¹' S), ?_, (U i).isOpen.isOpenMap_subtype_val _ (hS.preimage (hρ i)),
      ⟨⟨y, hyU⟩, ?_, rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hsub := (hcrit z).1 hz
      rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at hsub
      obtain ⟨b, hb⟩ := hinj z.val
      let f : LinearMap.range b →ₗ[R z.val] F z.val :=
        (g i z).comp (LinearEquiv.ofInjective b hb).symm.toLinearMap
      have hfs : Function.Surjective f := by
        intro w
        obtain ⟨v, rfl⟩ := hsub w
        exact ⟨LinearEquiv.ofInjective b hb v, by simp [f]⟩
      have hfi := OrzechProperty.injective_of_surjective_of_submodule f hfs
      have hgi' : Function.Injective (g i z) := by
        intro u v huv
        have := @hfi (LinearEquiv.ofInjective b hb u) (LinearEquiv.ofInjective b hb v) (by simp [f, huv])
        simpa using this
      exact ⟨LinearEquiv.ofBijective (g i z) ⟨hgi', hsub⟩⟩
    · show ρ i ⟨y, hyU⟩ ∈ S
      rw [hcrit, Submodule.Quotient.subsingleton_iff, hgi, LinearMap.range_eq_top]
      exact e.surjective
  have hgood : IsOpen good := by
    have : good = (p '' freeᶜ)ᶜ := by
      ext t
      simp only [good, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
      exact ⟨fun h y hy hpy => hy (h y hpy), fun h y hpy => by_contra fun hy => h y hy hpy⟩
    rw [this, isOpen_compl_iff]
    exact p.isClosedMap _ hfree.isClosed_compl
  refine ⟨hfree, hgood, ⟨q '' good, q.isOpenMap _ hgood⟩, fun m => ?_⟩
  simp only [TopologicalSpace.Opens.mem_mk, Set.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨t, h, ht⟩, fun ⟨t, h, ht⟩ => ⟨t, ht, h⟩⟩
