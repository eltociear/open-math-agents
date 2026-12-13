import OMAStatements.S_mo_330494
import Mathlib

namespace OMA.P_mo_330494
open OMA.S_mo_330494

theorem avg_apply {Γ : Type*} [Group Γ] [Fintype Γ] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Γ →* (V →ₗ[ℝ] V)) (v : V) :
    groupAverage ρ v = ((Fintype.card Γ : ℝ)⁻¹) • ∑ g : Γ, ρ g v := by
  simp [groupAverage, LinearMap.sum_apply]

end OMA.P_mo_330494

/-- The group average is the projection onto invariants commuting with Δ, so averaging an eigenvector gives an invariant eigenvector, and the spectral inclusion is immediate. -/
theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  intro Γ _ _ V _ _ ρ Δ hΔ
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ v : V, OMA.S_mo_330494.groupAverage ρ v ∈ OMA.S_mo_330494.invariantSubspace ρ := by
    intro v
    show ∀ g : Γ, ρ g (OMA.S_mo_330494.groupAverage ρ v) = OMA.S_mo_330494.groupAverage ρ v
    intro h
    rw [OMA.P_mo_330494.avg_apply, map_smul, map_sum]
    congr 1
    calc ∑ g : Γ, ρ h (ρ g v) = ∑ g : Γ, ρ (h * g) v := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_mul]
          rfl
      _ = ∑ g : Γ, ρ g v := Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => rfl)
  have h2 : ∀ v : V, v ∈ OMA.S_mo_330494.invariantSubspace ρ →
      OMA.S_mo_330494.groupAverage ρ v = v := by
    intro v hv
    have hv' : ∀ g : Γ, ρ g v = v := hv
    rw [OMA.P_mo_330494.avg_apply]
    have hsum : ∑ g : Γ, ρ g v = (Fintype.card Γ : ℝ) • v := by
      calc ∑ g : Γ, ρ g v = ∑ _g : Γ, v := Finset.sum_congr rfl (fun g _ => hv' g)
        _ = (Fintype.card Γ : ℝ) • v := by
          simp [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have h3 : ∀ v : V, Δ (OMA.S_mo_330494.groupAverage ρ v) =
      OMA.S_mo_330494.groupAverage ρ (Δ v) := by
    intro v
    rw [OMA.P_mo_330494.avg_apply, OMA.P_mo_330494.avg_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    exact LinearMap.congr_fun (hΔ g) v
  refine ⟨h1, h2, h3, fun lam => ⟨?_, ?_⟩,
    fun hyp lam ⟨h, hinv, hne, he⟩ => hyp lam ⟨h, hne, he⟩⟩
  · rintro ⟨h, hinv, hne, he⟩
    exact ⟨h, he, by rw [h2 h hinv]; exact hne⟩
  · rintro ⟨h, he, hne⟩
    refine ⟨_, h1 h, hne, ?_⟩
    rw [h3, ← map_smul (OMA.S_mo_330494.groupAverage ρ) lam h,
      ← map_add (OMA.S_mo_330494.groupAverage ρ), he, map_zero]
