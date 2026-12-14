import OMAStatements.S_mo_495896
import Mathlib

/-- The map is the restriction of α to the kernels; it is forced by the compatibility condition, and injectivity/surjectivity are diagram chases. -/
theorem OMA.solution : type_of% @OMA.S_mo_495896.main := by
  intro A B A' B' _ _ _ _ f g α β h
  have hc : ∀ a, β (f a) = g (α a) := fun a => DFunLike.congr_fun h a
  have hmem : ∀ x : f.ker, (α.comp f.ker.subtype) x ∈ g.ker := by
    intro x
    rw [MonoidHom.mem_ker]
    show g (α x.1) = 1
    rw [← hc, MonoidHom.mem_ker.1 x.2, map_one]
  let γ : f.ker →* g.ker := (α.comp f.ker.subtype).codRestrict g.ker hmem
  have hγ : ∀ x : f.ker, (γ x : A') = α x.1 := fun x => rfl
  have hinj : Function.Injective α → Function.Injective γ := by
    intro hα x y hxy
    apply Subtype.ext
    apply hα
    rw [← hγ, ← hγ, hxy]
  have hsurj : Function.Surjective α → Function.Injective β → Function.Surjective γ := by
    intro hα hβ y
    obtain ⟨a, ha⟩ := hα y.1
    have hk : a ∈ f.ker := by
      rw [MonoidHom.mem_ker]
      apply hβ
      rw [hc, ha, map_one]
      exact MonoidHom.mem_ker.1 y.2
    exact ⟨⟨a, hk⟩, Subtype.ext ha⟩
  refine ⟨γ, ⟨hγ, hinj, hsurj, fun ha hb => ⟨hinj ha.1, hsurj ha.2 hb.1⟩⟩, ?_⟩
  rintro γ' ⟨h', -⟩
  exact MonoidHom.ext fun x => Subtype.ext (by rw [h', hγ])
