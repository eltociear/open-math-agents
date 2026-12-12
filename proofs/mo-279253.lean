import OMAStatements.S_mo_279253
import Mathlib

/-- The Reynolds operator is the average over the group, `ρ x = |G|⁻¹ • ∑ g, g • x`. -/
theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ hcard
  refine ⟨fun x => (Fintype.card G : k)⁻¹ • ∑ g : G, g • x, ?_, ?_, ?_, ?_⟩
  · intro x g
    show g • ((Fintype.card G : k)⁻¹ • ∑ h : G, h • x) = (Fintype.card G : k)⁻¹ • ∑ h : G, h • x
    rw [smul_comm, Finset.smul_sum]
    congr 1
    simp only [← mul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
  · intro a ha
    show (Fintype.card G : k)⁻¹ • ∑ h : G, h • a = a
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro x y
    show (Fintype.card G : k)⁻¹ • ∑ h : G, h • (x + y) =
      (Fintype.card G : k)⁻¹ • ∑ h : G, h • x + (Fintype.card G : k)⁻¹ • ∑ h : G, h • y
    simp only [smul_add, Finset.sum_add_distrib]
  · intro a x ha
    show (Fintype.card G : k)⁻¹ • ∑ h : G, h • (a * x) =
      a * ((Fintype.card G : k)⁻¹ • ∑ h : G, h • x)
    simp only [smul_mul', ha, ← Finset.mul_sum, mul_smul_comm]
