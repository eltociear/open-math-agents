import OMAStatements.S_mo_275572
import Mathlib

namespace OMA.P_mo_275572
open OMA.S_mo_275572

lemma prodFin_eq {R : Type} [CommRing R] (k : Nat) (f : Nat → R) :
    prodFin k f = ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [prodFin]
  | succ k ih => rw [prodFin, ih, Finset.prod_range_succ]

lemma sumFin_eq {R : Type} [CommRing R] (k : Nat) (f : Nat → R) :
    sumFin k f = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih => rw [sumFin, ih, Finset.sum_range_succ]

lemma shift_rev (m j : Nat) (hj : j < m) : spehShift m (m - 1 - j) = -spehShift m j := by
  unfold spehShift
  have h1 : ((m - 1 - j : Nat) : ℚ) = ((m - 1 : Nat) : ℚ) - j := by
    rw [Nat.cast_sub (by omega)]
  rw [h1]; ring

end OMA.P_mo_275572

open OMA.S_mo_275572 OMA.P_mo_275572 in
/-- Unfold finite products to Finset products; the shift symmetry j ↦ m-1-j gives the
antisymmetry, zero sum and functional equation; at m ≥ 2 the j = m-1 factor vanishes. -/
theorem OMA.solution : type_of% @OMA.S_mo_275572.main := by
  refine ⟨?_, shift_rev, ?_, ?_, ?_, ?_⟩
  · intro K _ d m α r T
    simp only [spehEulerInv, localEulerInv, mul_assoc]
  · intro m hm
    rw [sumFin_eq]
    have h := Finset.sum_range_reflect (fun j => spehShift m j) m
    have h2 : ∑ j ∈ Finset.range m, spehShift m (m - 1 - j) =
        ∑ j ∈ Finset.range m, -spehShift m j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact shift_rev m j (Finset.mem_range.1 hj)
    rw [h2, Finset.sum_neg_distrib] at h
    linarith
  · intro K _ m L Ldual eps hL s
    simp only [spehCompletedL, prodFin_eq]
    rw [← Finset.prod_mul_distrib]
    simp only [hL]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => Ldual (1 - s + spehShift m j)) m]
    apply Finset.prod_congr rfl
    intro j hj
    rw [shift_rev m j (Finset.mem_range.1 hj)]
    ring_nf
  · intro K _ d α r T
    simp [spehEulerInv, localEulerInv, prodFin]
  · intro m hm
    constructor
    · simp only [spehEulerInv, prodFin_eq]
      apply Finset.prod_eq_zero (i := m - 1) (Finset.mem_range.2 (by omega))
      simp only [Finset.range_one, Finset.prod_singleton, one_mul]
      rw [← zpow_add₀ (by norm_num)]
      have : 2 * ((m - 1 : Nat) : Int) - ((m - 1 : Nat) : Int) + (1 - (m : Int)) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; simp
    · simp only [localEulerInv, prodFin, one_mul]
      apply pow_ne_zero
      rw [sub_ne_zero]
      intro h
      have h2 : (2:ℚ) ^ (1 - (m : Int)) < 1 := by
        apply zpow_lt_one_of_neg₀ (by norm_num); omega
      linarith
