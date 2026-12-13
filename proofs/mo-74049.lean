import OMAStatements.S_mo_74049
import Mathlib

namespace OMA.P_mo_74049

open OMA.S_mo_74049

variable {H k V : Type*} [Group H] [Fintype H] [Field k] [AddCommGroup V]
  [Module k V] [DistribMulAction H V] [SMulCommClass k H V]

theorem avg_apply (v : V) :
    avgMap H k V v = (Fintype.card H : k)⁻¹ • ∑ h : H, h • v := rfl

theorem smul_avg (h : H) (v : V) : h • avgMap H k V v = avgMap H k V v := by
  rw [avg_apply, ← smul_comm (Fintype.card H : k)⁻¹ h, Finset.smul_sum]
  congr 1
  simp only [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun x => rfl)

theorem avg_smul (h : H) (v : V) : avgMap H k V (h • v) = avgMap H k V v := by
  rw [avg_apply, avg_apply]
  congr 1
  simp only [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => rfl)

theorem avg_inv (hc : (Fintype.card H : k) ≠ 0) (v : V) (hv : ∀ h : H, h • v = v) :
    avgMap H k V v = v := by
  rw [avg_apply]
  simp only [hv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]

end OMA.P_mo_74049

/-- Reindexing the sum by left/right translation gives invariance of the average on both sides; an invariant vector averages to itself since |H| is invertible. -/
theorem OMA.solution : type_of% @OMA.S_mo_74049.main := by
  intro H k V _ _ _ _ _ _ _ hc
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact OMA.P_mo_74049.avg_inv hc _ (fun h => OMA.P_mo_74049.smul_avg h v)
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ h
      exact OMA.P_mo_74049.smul_avg h w
    · intro hv
      exact ⟨v, OMA.P_mo_74049.avg_inv hc v hv⟩
  · intro h v
    exact ⟨OMA.P_mo_74049.smul_avg h v, OMA.P_mo_74049.avg_smul h v⟩
