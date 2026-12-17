import OMAStatements.S_mo_101332
import Mathlib

namespace OMA.P_mo_101332
open OMA.S_mo_101332

theorem sumFin_eq {k : Type} [Field k] (m : Nat) (g : Nat → k) :
    sumFin m g = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumFin, ih, Finset.sum_range_succ]

theorem lead {k : Type} [Field k] (P Q : Nat → k) (d q : Nat)
    (hqd : q < d) (hP : HasDeg P d) (hQ : HasDeg Q q) :
    wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q) := by
  unfold wronskian polySub polyMul polyDeriv
  rw [sumFin_eq, sumFin_eq]
  have h1 : ∑ i ∈ Finset.range (d + q - 1 + 1), ((i + 1 : Nat) : k) * P (i + 1) * Q (d + q - 1 - i) =
      (d : k) * P d * Q q := by
    rw [Finset.sum_eq_single (d - 1)]
    · rw [show d - 1 + 1 = d by omega, show d + q - 1 - (d - 1) = q by omega]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases h : d < i + 1
      · rw [hP.2 _ h]; ring
      · rw [hQ.2 _ (by omega)]; ring
    · intro h; rw [Finset.mem_range] at h; omega
  have h2 : ∑ i ∈ Finset.range (d + q - 1 + 1),
      P i * (((d + q - 1 - i + 1 : Nat) : k) * Q (d + q - 1 - i + 1)) = (q : k) * P d * Q q := by
    rw [Finset.sum_eq_single d]
    · rcases Nat.eq_zero_or_pos q with h0 | hpos
      · subst h0; rw [hQ.2 _ (by omega)]; simp
      · rw [show d + q - 1 - d + 1 = q by omega]; ring
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases h : d < i
      · rw [hP.2 _ h]; ring
      · rw [hQ.2 _ (by omega)]; ring
    · intro h; rw [Finset.mem_range] at h
      have hq0 : q = 0 := by omega
      subst hq0
      rw [hQ.2 _ (by omega)]; ring
  rw [h1, h2, Nat.cast_sub hqd.le]; ring

theorem mulOne {k : Type} [Field k] (P : Nat → k) (n : Nat) : polyMul P (polyOne k) n = P n := by
  unfold polyMul polyOne
  rw [sumFin_eq, Finset.sum_eq_single n]
  · simp
  · intro i hi hne; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]; ring
  · intro h; simp at h

theorem derivOne {k : Type} [Field k] (n : Nat) : polyDeriv (polyOne k) n = 0 := by
  simp [polyDeriv, polyOne]

theorem derivX {k : Type} [Field k] (n : Nat) : polyDeriv (polyX k) n = polyOne k n := by
  unfold polyDeriv polyX polyOne
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]; ring

theorem mulX {k : Type} [Field k] (P : Nat → k) (n : Nat) :
    polyMul P (polyX k) n = if n = 0 then 0 else P (n - 1) := by
  unfold polyMul polyX
  rw [sumFin_eq]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h, Finset.sum_eq_single (n - 1)]
    · rw [if_pos (by omega)]; ring
    · intro i hi hne; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]; ring
    · intro h'; rw [Finset.mem_range] at h'; omega

theorem mulZero {k : Type} [Field k] (P : Nat → k) (n : Nat) :
    polyMul P (fun _ => 0) n = 0 := by
  simp [polyMul, sumFin_eq]

end OMA.P_mo_101332

open OMA.S_mo_101332 OMA.P_mo_101332 in
/-- Leading Wronskian coefficient by isolating single terms of the Cauchy sums; congruences follow since that coefficient must vanish; explicit Wronskians for t^d+t and (t^d+1)/t. -/
theorem OMA.solution : type_of% @OMA.S_mo_101332.main := by
  refine ⟨fun k _ P Q d q hqd hP hQ => lead P Q d q hqd hP hQ, ?_, ?_, ?_⟩
  · intro k _ p hp P Q d q hd hqd hP hQ hW
    have := lead P Q d q hqd hP hQ
    rw [hW.2 _ (by omega)] at this
    have hne : P d * Q q ≠ 0 := mul_ne_zero hP.1 hQ.1
    have : ((d - q : Nat) : k) = 0 := by
      rcases mul_eq_zero.1 this.symm with h | h
      · exact h
      · exact absurd h hne
    exact (hp.2 _).1 this
  · intro k _ p hp
    refine ⟨fun d hd hpd => ⟨⟨by simp [polyZeroModP], fun i hi => ?_⟩,
      ⟨by simp [polyOne], fun i hi => by simp [polyOne]; try omega⟩, ?_, fun i hi => ?_⟩,
      fun d hd hpd => ⟨⟨by simp [polyOneModP], fun i hi => ?_⟩,
      ⟨by simp [polyX], fun i hi => by simp [polyX]; try omega⟩, by simp [polyOneModP]; try omega, ?_, fun i hi => ?_⟩⟩
    · simp only [polyZeroModP]; rw [if_neg (by omega), if_neg (by omega)]
    · have e : (polyDeriv (polyOne k)) = fun _ => 0 := funext (fun n => derivOne n)
      simp only [wronskian, polySub, mulOne, e, mulZero, sub_zero, polyDeriv, polyZeroModP]
      simp; try omega
    · have e : (polyDeriv (polyOne k)) = fun _ => 0 := funext (fun n => derivOne n)
      simp only [wronskian, polySub, mulOne, e, mulZero, sub_zero, polyDeriv, polyZeroModP]
      by_cases h : i + 1 = d
      · have hc : ((d : Nat) : k) = 0 := (hp.2 _).2 hpd
        rw [← h] at hc
        simp [hc]
      · simp [h]; intro h'; omega
    · simp only [polyOneModP]; rw [if_neg (by omega), if_neg (by omega)]
    · have e : (polyDeriv (polyX k)) = polyOne k := funext (fun n => derivX n)
      simp only [wronskian, polySub, mulX, e, mulOne]
      simp [polyOneModP]; try omega
    · have e : (polyDeriv (polyX k)) = polyOne k := funext (fun n => derivX n)
      simp only [wronskian, polySub, mulX, e, mulOne, if_neg (show i ≠ 0 by omega), polyDeriv,
        show i - 1 + 1 = i by omega, polyOneModP]
      by_cases h : i = d
      · subst h
        have : ((i - 1 : Nat) : k) = 0 := (hp.2 _).2 hpd
        rw [Nat.cast_sub (by omega)] at this
        simp only [Nat.cast_one] at this
        (try simp) <;> linear_combination this
      · simp [h]; try omega
  · intro g d e w hg hd he h
    omega
