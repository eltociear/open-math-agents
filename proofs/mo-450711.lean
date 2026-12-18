import OMAStatements.S_mo_450711
open Module

namespace OMA.P_mo_450711

theorem block_apply {U K H : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup H] [Module ℂ H]
    (B : K →ₗ[ℂ] U) (C : U →ₗ[ℂ] H) (D : K →ₗ[ℂ] H) (p : U × K) :
    OMA.S_mo_450711.block B C D p = (p.1 + B p.2, C p.1 + D p.2) := rfl

noncomputable def kerEquiv {U K H : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup H] [Module ℂ H]
    (B : K →ₗ[ℂ] U) (C : U →ₗ[ℂ] H) (D : K →ₗ[ℂ] H) :
    LinearMap.ker (OMA.S_mo_450711.block B C D) ≃ₗ[ℂ] LinearMap.ker (D - C.comp B) where
  toFun p := ⟨p.1.2, by
    have hp := p.2
    simp only [LinearMap.mem_ker, block_apply, Prod.mk_eq_zero] at hp
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply]
    have h1 : B p.1.2 = -p.1.1 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hp.1
    rw [h1, map_neg, sub_neg_eq_add, add_comm]; exact hp.2⟩
  invFun v := ⟨(-B v.1, v.1), by
    have hv := v.2
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      sub_eq_zero] at hv
    simp only [LinearMap.mem_ker, block_apply, Prod.mk_eq_zero, map_neg]
    exact ⟨neg_add_cancel _, by rw [hv, neg_add_cancel]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    obtain ⟨⟨u, v⟩, hp⟩ := p
    simp only [LinearMap.mem_ker, block_apply, Prod.mk_eq_zero] at hp
    ext
    · simp only; rw [eq_comm, ← add_eq_zero_iff_eq_neg]; exact hp.1
    · rfl
  right_inv v := rfl

end OMA.P_mo_450711

/-- ker(block) ≅ ker(D - CB) via the K-coordinate, so dim ≥ dim K iff D = CB; the dimension identity is arithmetic with χ = k - dim H. -/
theorem OMA.solution : type_of% @OMA.S_mo_450711.main := by
  intro U K H _ _ _ _ _ _ _ _ _ B C D g r₁ r₂ k d₁ d₂ hk hchi
  constructor
  · rw [(OMA.P_mo_450711.kerEquiv B C D).finrank_eq]
    constructor
    · intro hle
      have hle' : finrank ℂ K ≤ finrank ℂ (LinearMap.ker (D - C.comp B)) := hk ▸ hle
      have htop : LinearMap.ker (D - C.comp B) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle')
      rw [LinearMap.ker_eq_top, sub_eq_zero] at htop
      exact htop
    · intro hD
      rw [hD, sub_self, LinearMap.ker_zero, finrank_top, hk]
  · rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hchi, hk]
    push_cast
    ring
