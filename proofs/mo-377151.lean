import OMAStatements.S_mo_377151
import Mathlib

/-- Big is closed under adding effective classes and contains the positive part since the ample summand is nef; the self-intersection drops by the negative definite quadratic form of the negative part. -/
theorem OMA.solution : type_of% @OMA.S_mo_377151.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ Eff Nef Amp hEff hAN
    refine ⟨?_, ?_⟩
    · rintro D ⟨A, hA, E₀, hE₀, rfl⟩ E hE
      exact ⟨A, hA, E₀ + E, hEff _ hE₀ _ hE, add_assoc _ _ _⟩
    · rintro D ⟨A, hA, E₀, hE₀, rfl⟩ P_D h
      exact ⟨A, hA, P_D - A, h A (hAN hA) (by rwa [add_sub_cancel_left]), by abel⟩
  · intro V _ _ I hSym r C a P_D hOrth hNeg
    have hS : ∀ w : V, I (∑ i : Fin r, a i • C i) w = ∑ i : Fin r, a i * I (C i) w := by
      intro w
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hS2 : ∀ u : V, I u (∑ j : Fin r, a j • C j) = ∑ j : Fin r, a j * I u (C j) := by
      intro u
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have hz : I P_D (∑ i : Fin r, a i • C i) = 0 := by
      rw [hS2]
      exact Finset.sum_eq_zero fun i _ => by rw [hOrth i, mul_zero]
    have hz' : I (∑ i : Fin r, a i • C i) P_D = 0 := by rw [hSym, hz]
    have hexp : I (P_D + ∑ i : Fin r, a i • C i) (P_D + ∑ i : Fin r, a i • C i)
        = I P_D P_D + ∑ i : Fin r, ∑ j : Fin r, a i * a j * I (C i) (C j) := by
      simp only [map_add, LinearMap.add_apply]
      rw [hz, hz', add_zero, zero_add]
      congr 1
      rw [hS]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hS2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    intro D
    have hD : I D D = I P_D P_D + ∑ i : Fin r, ∑ j : Fin r, a i * a j * I (C i) (C j) := hexp
    rw [hD]
    refine ⟨?_, fun ha => by linarith [hNeg a ha]⟩
    by_cases ha : a = 0
    · simp [ha]
    · linarith [hNeg a ha]
