import OMAStatements.S_mo_423042
import Mathlib

namespace OMA.P_mo_423042

noncomputable def T (R : Type) [CommRing R] {N : ℕ} (c : Fin N) :
    MonoidAlgebra R (Equiv.Perm (Fin N)) :=
  ∑ i : Fin N, MonoidAlgebra.single (Equiv.swap i c) (1 : R)

lemma single_mul_T (R : Type) [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N)) (c : Fin N) :
    MonoidAlgebra.single σ (1 : R) * T R c = T R (σ c) * MonoidAlgebra.single σ (1 : R) := by
  unfold T
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp σ (fun i => MonoidAlgebra.single (Equiv.swap i (σ c)) (1 : R) *
      MonoidAlgebra.single σ (1 : R)))
  show _ = MonoidAlgebra.single (Equiv.swap (σ i) (σ c)) (1 : R) * MonoidAlgebra.single σ (1 : R)
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    Equiv.mul_swap_eq_swap_mul]

lemma comm_T (R : Type) [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N)) (c : Fin N)
    (h : σ c = c) : Commute (MonoidAlgebra.single σ (1 : R)) (T R c) := by
  have h1 := single_mul_T R σ c
  rw [h] at h1
  exact h1

end OMA.P_mo_423042

open OMA.S_mo_423042 OMA.P_mo_423042 in
/-- Write X2 = T_b - 1 and X1 = T_a - 1 - s where T_c is the sum of all swaps with c (including the identity); conjugation gives e_σ T_c = T_{σ c} e_σ, from which all four claims follow by ring manipulations. -/
theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  intro R _ m a b X1 X2 s
  have hba : b ≠ a := by
    intro h
    have h1 : m + 1 = m := congrArg Fin.val h
    omega
  have hbj : ∀ j : Fin m, b ≠ j.castSucc.castSucc := by
    intro j h
    have h1 : m + 1 = (j : ℕ) := congrArg Fin.val h
    have h2 := j.isLt
    omega
  have hs : s = MonoidAlgebra.single (Equiv.swap a b) (1 : R) := rfl
  have hss : s * s = 1 := by
    rw [hs, MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one, MonoidAlgebra.one_def]
  have key2 : T R b = X2 + 1 := by
    unfold T
    rw [Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) rfl
      ((congrArg (fun p => MonoidAlgebra.single p (1 : R)) (Equiv.swap_self _)).trans
        MonoidAlgebra.one_def.symm)
  have key1 : T R a = X1 + 1 + s := by
    unfold T
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      ((congrArg (fun p => MonoidAlgebra.single p (1 : R)) (Equiv.swap_self _)).trans
        MonoidAlgebra.one_def.symm))
      (congrArg (fun p => MonoidAlgebra.single p (1 : R)) (Equiv.swap_comm _ _))
  have hX2 : X2 = T R b - 1 := by rw [key2]; abel
  have hX1 : X1 = T R a - 1 - s := by rw [key1]; abel
  have hsT : s * T R b = T R a * s := by
    have h1 := single_mul_T R (Equiv.swap a b) b
    rwa [Equiv.swap_apply_right] at h1
  refine ⟨?_, hss, ?_, ?_⟩
  · intro σ ha hb eσ
    have cs : Commute eσ s := by
      show MonoidAlgebra.single σ (1 : R) * MonoidAlgebra.single (Equiv.swap a b) (1 : R) =
        MonoidAlgebra.single (Equiv.swap a b) (1 : R) * MonoidAlgebra.single σ (1 : R)
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        Equiv.mul_swap_eq_swap_mul, ha, hb]
    have cTa : Commute eσ (T R a) := comm_T R σ a ha
    have cTb : Commute eσ (T R b) := comm_T R σ b hb
    refine ⟨?_, ?_, cs.eq⟩
    · rw [hX1]
      exact ((cTa.sub_right (Commute.one_right _)).sub_right cs).eq
    · rw [hX2]
      exact (cTb.sub_right (Commute.one_right _)).eq
  · rw [hX1, hX2, mul_sub, sub_mul, sub_mul, hsT, hss, mul_one, one_mul]
    abel
  · have c1 : Commute X1 (T R b) := by
      show Commute (jmX1 R m) (T R b)
      unfold jmX1
      refine Commute.sum_left _ _ _ fun j _ => ?_
      exact comm_T R _ b (Equiv.swap_apply_of_ne_of_ne (hbj j) hba)
    rw [hX2]
    exact (c1.sub_right (Commute.one_right _)).eq
