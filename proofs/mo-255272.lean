import OMAStatements.S_mo_255272
import Mathlib

/-- For self-adjoint Q the orthogonal complement of the range is the kernel, the complement of the kernel is invariant, and Q is injective there since a vector in both the kernel and its complement is zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hQ
  have h1 : (LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro h
      have h2 : inner ℝ (Q (Q x)) x = 0 := h (Q (Q x)) ⟨Q x, rfl⟩
      rw [hQ] at h2
      exact inner_self_eq_zero.mp h2
    · rintro h _ ⟨y, rfl⟩
      show inner ℝ (Q y) x = 0
      rw [hQ, show Q x = 0 from h, inner_zero_right]
  refine ⟨h1, ?_, ?_⟩
  · intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← hQ, show Q u = 0 from hu, inner_zero_left]
  · intro x y hxy
    have hxy' : Q x.1 = Q y.1 := hxy
    have hk : x.1 - y.1 ∈ LinearMap.ker Q.toLinearMap := by
      rw [LinearMap.mem_ker]
      show Q (x.1 - y.1) = 0
      rw [map_sub, hxy', sub_self]
    have hp : x.1 - y.1 ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.sub_mem _ x.2 y.2
    have h3 : inner ℝ (x.1 - y.1) (x.1 - y.1) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hk hp
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h3))
