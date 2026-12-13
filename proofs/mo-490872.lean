import OMAStatements.S_mo_490872
import Mathlib

/-- The map on cosets induced by the inclusion is well defined, equivariant and injective because membership in the pulled-back subgroup is membership in L; uniqueness holds since cosets of elements of G exhaust the quotient. -/
theorem OMA.solution : type_of% @OMA.S_mo_490872.main := by
  intro H _ G L
  have hrel : ∀ a b : G, QuotientGroup.leftRel (L.subgroupOf G) a b →
      QuotientGroup.leftRel L (a : H) (b : H) := by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [Subgroup.mem_subgroupOf] using h
  refine ⟨Quotient.map' (fun g : G => (g : H)) hrel, ⟨fun g => rfl, ?_, ?_⟩, ?_⟩
  · intro g q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  · intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    have h' : ((a : H) : H ⧸ L) = ((b : H) : H ⧸ L) := h
    rw [QuotientGroup.eq] at h' ⊢
    simpa [Subgroup.mem_subgroupOf] using h'
  · rintro ι ⟨h1, -, -⟩
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [h1]
    rfl
