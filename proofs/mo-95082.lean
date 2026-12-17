import OMAStatements.S_mo_95082
import Mathlib

namespace OMA.P_mo_95082
open OMA.S_mo_95082

theorem countFin_eq (n : Nat) (p : Fin n → Bool) :
    countFin n p = ∑ i, (if p i then 1 else 0) := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin, ih, Fin.sum_univ_castSucc, add_comm]
    rfl

theorem pair (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (h : ∀ i : Fin N, conj (conj i) = i) :
    realTypeCount N conj isReal + quatTypeCount N conj isReal +
      2 * complexPairCount N conj = N := by
  simp only [realTypeCount, quatTypeCount, complexPairCount, countFin_eq]
  have e : ∑ i : Fin N, (if decide ((conj i).val < i.val) then 1 else 0)
      = ∑ i : Fin N, (if decide (i.val < (conj i).val) then 1 else 0) := by
    exact (Fintype.sum_bijective conj (Function.Involutive.bijective h) _ _
      (fun x => by rw [h])).symm
  have hN : ∑ i : Fin N, ((if decide (conj i = i) then 1 else 0) +
      (if decide (i.val < (conj i).val) then 1 else 0) +
      (if decide ((conj i).val < i.val) then 1 else 0)) = N := by
    refine Eq.trans ?_ (show ∑ _i : Fin N, (1 : Nat) = N by simp)
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy i.val (conj i).val with hl | he | hg
    · have : conj i ≠ i := fun e => by rw [e] at hl; exact lt_irrefl _ hl
      simp [hl, this, not_lt.mpr hl.le]
    · have : conj i = i := Fin.ext he.symm
      simp [this]
    · have : conj i ≠ i := fun e => by rw [e] at hg; exact lt_irrefl _ hg
      simp [hg, this, not_lt.mpr hg.le]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e] at hN
  refine Eq.trans ?_ hN
  rw [two_mul, ← add_assoc, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  cases isReal i <;> by_cases hc : conj i = i <;> simp [hc]

theorem fixall (N : Nat) (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (h : ∀ i : Fin N, conj (conj i) = i) :
    complexPairCount N conj = 0 ↔ ∀ i : Fin N, conj i = i := by
  constructor
  · intro h0 i
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · have : (1 : Nat) ≤ complexPairCount N conj := by
        rw [complexPairCount, countFin_eq]
        calc (1 : Nat) = (if decide ((conj i).val < (conj (conj i)).val) then 1 else 0) := by
                simp [h, hl]
          _ ≤ _ := Finset.single_le_sum (f := fun j : Fin N =>
                (if decide (j.val < (conj j).val) then 1 else 0)) (by intros; positivity)
                (Finset.mem_univ _)
      omega
    · have : (1 : Nat) ≤ complexPairCount N conj := by
        rw [complexPairCount, countFin_eq]
        calc (1 : Nat) = (if decide (i.val < (conj i).val) then 1 else 0) := by
                simp [hl]
          _ ≤ _ := Finset.single_le_sum (f := fun j : Fin N =>
                (if decide (j.val < (conj j).val) then 1 else 0)) (by intros; positivity)
                (Finset.mem_univ _)
      omega
  · intro hall
    rw [complexPairCount, countFin_eq]
    apply Finset.sum_eq_zero
    intro i _
    simp [hall i]

end OMA.P_mo_95082

open OMA.S_mo_95082 OMA.P_mo_95082 in
/-- Count via Finset sums; involution pairing gives r+q+2c=N, the rest is case analysis on n mod 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_95082.main := by
  refine ⟨pair, ?_, ?_, ?_, ?_, ?_⟩
  · intro N conj isReal h
    have hp := pair N conj isReal h
    refine ⟨?_, ?_⟩
    · intro n hn
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hm <;>
        simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, hm]
    · intro k hk
      have h1 : (4 * k + 1) % 4 = 1 := by omega
      have h3 : (4 * k + 3) % 4 = 3 := by omega
      have h2 : 2 ≤ 4 * k + 1 := by omega
      have h2' : 2 ≤ 4 * k + 3 := by omega
      simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h1, h3, h2, h2']
      omega
  · intro n hn
    simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, realTypeCount,
      quatTypeCount, complexPairCount, countFin, hn]
  · intro N conj isReal k h ⟨i₀, hi₀, hr⟩
    have hp := pair N conj isReal h
    have h3 : (4 * k + 3) % 4 = 3 := by omega
    have hr1 : 1 ≤ realTypeCount N conj isReal := by
      rw [realTypeCount, countFin_eq]
      calc (1 : Nat) = (if (decide (conj i₀ = i₀) && isReal i₀) then 1 else 0) := by
              simp [hi₀, hr]
        _ ≤ _ := Finset.single_le_sum (f := fun j : Fin N =>
              (if (decide (conj j = j) && isReal j) then 1 else 0)) (by intros; positivity)
              (Finset.mem_univ _)
    simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h3]
    omega
  · intro N conj isReal k h
    have h3 : (4 * k + 3) % 4 = 3 := by omega
    rw [← fixall N conj isReal h]
    simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h3]
  · refine ⟨![0, 2, 1], fun _ => true, by decide, ⟨0, by decide, rfl⟩, ?_⟩
    intro k hk
    have h1 : (4 * k + 1) % 4 = 1 := by omega
    have h3 : (4 * k + 3) % 4 = 3 := by omega
    have h2 : 2 ≤ 4 * k + 1 := by omega
    have h2' : 2 ≤ 4 * k + 3 := by omega
    have er : realTypeCount 3 ![0, 2, 1] (fun _ => true) = 1 := by decide
    have eq : quatTypeCount 3 ![0, 2, 1] (fun _ => true) = 0 := by decide
    have ec : complexPairCount 3 ![0, 2, 1] = 1 := by decide
    simp [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h1, h3, h2, h2',
      er, eq, ec]
