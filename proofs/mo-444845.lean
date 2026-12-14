import OMAStatements.S_mo_444845
open CategoryTheory

/-- Each part is a direct diagram chase from bijectivity of precomposition with the universal map. -/
theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T T₁ T₂ u₁ u₂ h₁ h₂
    obtain ⟨f, hf⟩ := (h₁ T₂).2 u₂
    obtain ⟨g, hg⟩ := (h₂ T₁).2 u₁
    dsimp only at hf hg
    refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
    · apply (h₁ T₁).1
      dsimp only
      rw [ι.map_comp, ← Category.assoc, hf, hg, ι.map_id, Category.comp_id]
    · apply (h₂ T₂).1
      dsimp only
      rw [ι.map_comp, ← Category.assoc, hg, hf, ι.map_id, Category.comp_id]
  · intro C D _ _ ι _ _ X A
    constructor
    · intro f g h
      dsimp only at h
      rw [Category.id_comp, Category.id_comp] at h
      exact ι.map_injective h
    · intro f
      exact ⟨ι.preimage f, by simp⟩
  · intro C D _ _ L ι adj T A
    have : (fun f : L.obj T ⟶ A => adj.unit.app T ≫ ι.map f) = adj.homEquiv T A := by
      funext f; rw [Adjunction.homEquiv_unit]
    rw [this]; exact (adj.homEquiv T A).bijective
  · intro C D _ _ ι T₁ T₂ P_C j₁ j₂ hPC T₁' T₂' P_D k₁ k₂ hPD u₁ u₂ h₁ h₂
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := hPC (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)
    refine ⟨u, hu1, hu2, ?_⟩
    intro A
    constructor
    · intro f g h
      dsimp only at h
      have e1 : k₁ ≫ f = k₁ ≫ g := by
        apply (h₁ A).1
        dsimp only
        rw [ι.map_comp, ι.map_comp, ← Category.assoc, ← Category.assoc, ← hu1,
          Category.assoc, Category.assoc, h]
      have e2 : k₂ ≫ f = k₂ ≫ g := by
        apply (h₂ A).1
        dsimp only
        rw [ι.map_comp, ι.map_comp, ← Category.assoc, ← Category.assoc, ← hu2,
          Category.assoc, Category.assoc, h]
      obtain ⟨w, -, huniq⟩ := hPD (k₁ ≫ f) (k₂ ≫ f)
      rw [huniq f ⟨rfl, rfl⟩, huniq g ⟨e1.symm, e2.symm⟩]
    · intro m
      obtain ⟨f₁, hf₁⟩ := (h₁ A).2 (j₁ ≫ m)
      obtain ⟨f₂, hf₂⟩ := (h₂ A).2 (j₂ ≫ m)
      obtain ⟨f, ⟨hf1, hf2⟩, -⟩ := hPD f₁ f₂
      refine ⟨f, ?_⟩
      dsimp only at hf₁ hf₂ ⊢
      obtain ⟨w, -, huniq⟩ := hPC (j₁ ≫ m) (j₂ ≫ m)
      have a1 : j₁ ≫ (u ≫ ι.map f) = j₁ ≫ m := by
        rw [← Category.assoc, hu1, Category.assoc, ← ι.map_comp, hf1, hf₁]
      have a2 : j₂ ≫ (u ≫ ι.map f) = j₂ ≫ m := by
        rw [← Category.assoc, hu2, Category.assoc, ← ι.map_comp, hf2, hf₂]
      rw [huniq (u ≫ ι.map f) ⟨a1, a2⟩, huniq m ⟨rfl, rfl⟩]
  · intro C D _ _ ι T T' u
    constructor
    · intro h A
      constructor
      · intro f g hfg
        dsimp only at hfg
        apply Quiver.Hom.unop_inj
        apply (h A.unop).1
        dsimp only
        have := congrArg Quiver.Hom.unop hfg
        simpa using this
      · intro m
        obtain ⟨f, hf⟩ := (h A.unop).2 m.unop
        dsimp only at hf
        refine ⟨f.op, ?_⟩
        dsimp only
        apply Quiver.Hom.unop_inj
        simpa using hf
    · intro h A
      constructor
      · intro f g hfg
        dsimp only at hfg
        apply Quiver.Hom.op_inj
        apply (h (Opposite.op A)).1
        dsimp only
        apply Quiver.Hom.unop_inj
        simpa using hfg
      · intro m
        obtain ⟨f, hf⟩ := (h (Opposite.op A)).2 m.op
        dsimp only at hf
        refine ⟨f.unop, ?_⟩
        dsimp only
        have := congrArg Quiver.Hom.unop hf
        simpa using this
  · intro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hα h2 ⟨T', u, hu⟩
    obtain ⟨f, hf⟩ := (hu A).2 α
    dsimp only at hf
    apply hα
    have h3 : twoD T' f = zD T' := by
      apply (hu A).1
      dsimp only
      rw [htwo, hf, h2, hz]
    rw [← hf, htf T' f h3, hz]
