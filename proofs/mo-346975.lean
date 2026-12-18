import OMAStatements.S_mo_346975
import Mathlib.CategoryTheory.Sites.LocallySurjective
open CategoryTheory

/-- The trivial topology ⊥ is subcanonical; its sheaves are presheaves, so an epi p is surjective at A, and a preimage of the identity gives a global section s with s ≫ p = id, with f from fullness of Yoneda. -/
theorem OMA.solution : type_of% @OMA.S_mo_346975.main := by
  have hsub := GrothendieckTopology.Subcanonical.of_le (J := (⊥ : GrothendieckTopology TopCat))
    (K := Sheaf.canonicalTopology _) bot_le
  refine ⟨⊥, hsub, ?_⟩
  intro A B R p q _ hp x
  have hls := (Sheaf.isLocallySurjective_iff_epi p).2 hp
  have hsurj : ∀ s, ∃ t, p.hom.app (Opposite.op A) t = s := by
    intro s
    have hmem := Presheaf.imageSieve_mem (⊥ : GrothendieckTopology TopCat) p.hom
      (U := Opposite.op A) s
    rw [GrothendieckTopology.bot_covering] at hmem
    have hid : (Presheaf.imageSieve p.hom s).arrows (𝟙 A) := by rw [hmem]; trivial
    obtain ⟨t, ht⟩ := hid
    exact ⟨t, by simpa using ht⟩
  obtain ⟨t, ht⟩ := hsurj (GrothendieckTopology.uliftYonedaEquiv _ (𝟙 _))
  refine ⟨A, 𝟙 A, _, (GrothendieckTopology.uliftYonedaEquiv _).symm t, ?_, ?_, ?_,
    ((GrothendieckTopology.uliftYoneda _).map_preimage _).symm⟩
  · simpa using Topology.IsOpenEmbedding.id
  · exact ⟨x, rfl⟩
  · rw [CategoryTheory.Functor.map_id]
    apply (GrothendieckTopology.uliftYonedaEquiv _).injective
    rw [GrothendieckTopology.uliftYonedaEquiv_comp, Equiv.apply_symm_apply, ht]
