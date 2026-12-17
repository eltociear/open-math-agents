import OMAStatements.S_mo_122724
import Mathlib

namespace OMA.P_mo_122724
open OMA.S_mo_122724

lemma key (d m : Nat) (h : m ≤ 2 * d) : signPow (2 * d - m) = signPow m := by
  have : (2 * d - m) % 2 = m % 2 := by omega
  simp only [signPow, this]

lemma sgnsq (n : Nat) : signPow n * signPow n = 1 := by
  unfold signPow; split_ifs <;> norm_num

lemma sumUpTo_eq (F : Nat → Int) (n : Nat) :
    sumUpTo F n = ∑ i ∈ Finset.range (n + 1), F i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]

lemma scale (w : Nat) (c1 c2 : Int) (p q : Nat → Int) :
    periodPairing w (fun m => c1 * p m) (fun m => c2 * q m) = c1 * c2 * periodPairing w p q := by
  simp only [periodPairing, sumUpTo_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma conjInv (d : Nat) (p q : Nat → Int) :
    periodPairing (2 * d) (actConj p) (actConj q) = periodPairing (2 * d) p q := by
  simp only [periodPairing, sumUpTo_eq, actConj]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * d := by simp at hj; omega
  rw [key d j hj']
  linear_combination (signPow j * p j * q (2 * d - j)) * sgnsq j

end OMA.P_mo_122724

open OMA.S_mo_122724 OMA.P_mo_122724 in
/-- Sign bookkeeping with signPow (2d-m) = signPow m and signPow^2 = 1, plus reflecting
the pairing sum j ↦ 2d - j. -/
theorem OMA.solution : type_of% @OMA.S_mo_122724.main := by
  refine ⟨?_, ?_, ⟨?_, scale⟩, ?_⟩
  · intro d p m
    refine ⟨fun h => ?_, ?_, ?_⟩
    · simp only [actS, if_pos h, if_pos (Nat.sub_le _ _), Nat.sub_sub_self h, key d m h]
      rw [← mul_assoc, sgnsq, one_mul]
    · simp only [actConj]; rw [← mul_assoc, sgnsq, one_mul]
    · by_cases h : m ≤ 2 * d
      · simp only [actS, actConj, if_pos h, key d m h]
      · simp [actS, actConj, h]
  · intro d p m
    refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_, fun hS => ?_⟩
    · simp only [evenPart, oddPart]; ring
    · simp only [actConj, evenPart]; linear_combination (p m) * sgnsq m
    · simp only [actConj, oddPart]; linear_combination (-(p m)) * sgnsq m
    · simp [evenPart, actConj, signPow, h]
    · simp [oddPart, actConj, signPow, h]
    · by_cases h : m ≤ 2 * d
      · have h1 := hS m
        simp only [actS, if_pos h, key d m h] at h1 ⊢
        simp only [evenPart, oddPart, actConj, key d m h]
        constructor
        · linear_combination (1 + signPow m) * h1
        · linear_combination (1 - signPow m) * h1
      · have h1 := hS m
        simp only [actS, if_neg h] at h1 ⊢
        simp only [evenPart, oddPart, actConj]
        have : p m = 0 := by linarith
        simp [this]
  · intro d p q
    have hsym : periodPairing (2 * d) p q = periodPairing (2 * d) q p := by
      simp only [periodPairing, sumUpTo_eq]
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ 2 * d := by simp at hj; omega
      have e : 2 * d + 1 - 1 - j = 2 * d - j := by omega
      rw [e, Nat.sub_sub_self hj', key d j hj']
      ring
    refine ⟨hsym, ?_, conjInv d p q, fun hp hq => ?_⟩
    · simp only [periodPairing, sumUpTo_eq]
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ 2 * d := by simp at hj; omega
      have e : 2 * d + 1 - 1 - j = 2 * d - j := by omega
      rw [e]
      simp only [actS, if_pos hj', if_pos (Nat.sub_le _ _), Nat.sub_sub_self hj', key d j hj']
      linear_combination (signPow j * p (2 * d - j) * q j) * sgnsq j
    · have h := conjInv d p q
      have hp' : actConj p = fun m => 1 * p m := funext fun j => by rw [hp]; ring
      have hq' : actConj q = fun m => (-1) * q m := funext fun j => by rw [hq]; ring
      rw [hp', hq', scale] at h
      linarith
  · intro d p
    have e : 2 * d - d = d := by omega
    have hd : d ≤ 2 * d := by omega
    refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · simp only [actS, if_pos hd, e, signPow, h1] at h2
      rw [if_pos trivial] at h2
      linarith
    · simp only [actS, if_pos hd, e, signPow, h1]
      simp
