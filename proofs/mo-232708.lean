import OMAStatements.S_mo_232708
import Mathlib

namespace OMA.P_mo_232708

lemma rank_flip {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] (Φ : A →ₗ[K] B →ₗ[K] K) :
    Module.finrank K (LinearMap.range Φ.flip) = Module.finrank K (LinearMap.range Φ) := by
  have e : Φ.flip = Φ.dualMap.comp (Module.Dual.eval K B) := by
    ext b a; simp [LinearMap.dualMap_apply]
  have hr : LinearMap.range (Module.Dual.eval K B) = ⊤ := by
    rw [← Module.evalEquiv_toLinearMap]
    exact LinearEquiv.range _
  rw [e, LinearMap.range_comp_of_range_eq_top _ hr]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range Φ

lemma quot_rank {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] (Φ : A →ₗ[K] B →ₗ[K] K) :
    Module.finrank K (A ⧸ LinearMap.ker Φ) = Module.finrank K (B ⧸ LinearMap.ker Φ.flip) := by
  rw [(LinearMap.quotKerEquivRange Φ).finrank_eq, (LinearMap.quotKerEquivRange Φ.flip).finrank_eq,
    rank_flip]

end OMA.P_mo_232708

open OMA.P_mo_232708 in
/-- Hodge-index style nondegeneracy, transport of A₁ onto A_cyc by L, and row rank = column rank of a bilinear form via dualMap. -/
theorem OMA.solution : type_of% @OMA.S_mo_232708.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ V _ _ B h hsym hpos hneg
    refine ⟨?_, ?_⟩
    · rw [LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have h1 : B h x = 0 := by rw [hsym, hx]; rfl
      have h2 := hneg x h1 hne
      rw [hx] at h2
      simp at h2
    · intro v
      refine ⟨B h v / B h h, ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos), sub_self]
  · intro K _ H₂ H₂d₂ _ _ _ _ _ _ pair A₁ A_cyc L hA hB hl hr
    refine ⟨?_, ?_, ?_⟩
    · have hm : A₁.map (L : H₂ →ₗ[K] H₂d₂) = A_cyc := by
        ext γ
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hA x hx
        · intro hγ; exact ⟨L.symm γ, hB γ hγ, by simp⟩
      rw [← hm, LinearEquiv.finrank_map_eq]
    · intro x hx h0
      exact hl x hx (fun y hy => h0 _ (hA y hy))
    · intro γ hγ h0
      have := hr (L.symm γ) (hB γ hγ) (fun x hx => by simpa using h0 x hx)
      rw [← L.apply_symm_apply γ, this, map_zero]
  · intro K _ A B _ _ _ _ _ _ Φ
    refine ⟨quot_rank Φ, fun hd => ?_⟩
    have q := quot_rank Φ
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ)
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ.flip)
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero]
    omega
