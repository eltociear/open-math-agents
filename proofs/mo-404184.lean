import OMAStatements.S_mo_404184
import Mathlib

/-- unfold the Gerstenhaber bracket; the commutator of derivations is a derivation, and Jacobi is formal -/
theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  have key : ∀ (d : A →ₗ[k] A),
      (∀ a b : A, OMA.S_mo_404184.gerstenhaber10 m d a b = 0) ↔
      (∀ a b : A, d (m a b) = m (d a) b + m a (d b)) := by
    intro d
    constructor
    · intro h a b
      have h3 := h a b
      unfold OMA.S_mo_404184.gerstenhaber10 at h3
      exact (sub_eq_zero.mp h3).symm
    · intro h a b
      unfold OMA.S_mo_404184.gerstenhaber10
      rw [h a b, sub_self]
  refine ⟨key, ?_, ?_⟩
  · intro d₁ d₂ h1 h2
    have h1' := (key d₁).mp h1
    have h2' := (key d₂).mp h2
    intro a b
    simp only [OMA.S_mo_404184.gerstenhaber10, OMA.S_mo_404184.commBracket, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub, h1', h2', map_add, LinearMap.add_apply]
    abel
  · intro d₁ d₂ d₃
    ext a
    simp only [OMA.S_mo_404184.commBracket, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub, LinearMap.zero_apply]
    abel
