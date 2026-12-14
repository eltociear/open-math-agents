import OMAStatements.S_mo_151909
import Mathlib

/-- Take the Riesz representative of Ψ in the Hilbert space H; the second identity follows since the orthogonal projection is self-adjoint and fixes k, and uniqueness since the inner product on H is nondegenerate. -/
theorem OMA.solution : type_of% @OMA.S_mo_151909.main := by
  intro E _ _ _ H _ Ψ
  have h1 : ∀ f : H, Ψ f = @inner ℂ _ _ ((InnerProductSpace.toDual ℂ H).symm Ψ) f := fun f =>
    (InnerProductSpace.toDual_symm_apply).symm
  refine ⟨(InnerProductSpace.toDual ℂ H).symm Ψ, ⟨h1, ?_⟩, ?_⟩
  · intro f
    rw [h1]
    set k := (InnerProductSpace.toDual ℂ H).symm Ψ with hk
    show @inner ℂ E _ (k : E) (H.starProjection f) = _
    rw [← Submodule.inner_starProjection_left_eq_right,
      (Submodule.starProjection_eq_self_iff).2 k.2]
  · rintro k' ⟨hk', -⟩
    apply ext_inner_right ℂ
    intro f
    rw [← hk', ← h1]
