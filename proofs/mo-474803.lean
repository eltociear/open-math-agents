import OMAStatements.S_mo_474803
import Mathlib

namespace OMA.P_mo_474803
open OMA.S_mo_474803

theorem padicLogAux_pow (p : Nat) (hp : 2 ≤ p) :
    ∀ j fuel, j ≤ fuel → padicLogAux p fuel (p ^ j) = j := by
  intro j
  induction j with
  | zero =>
    intro fuel _
    cases fuel with
    | zero => simp [padicLogAux]
    | succ f =>
      simp only [padicLogAux, pow_zero]
      rw [if_neg]
      rintro ⟨_, _, h⟩
      rw [Nat.one_mod_eq_zero_iff] at h
      omega
  | succ j ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [padicLogAux]
    rw [if_pos ⟨hp, by positivity, by simp [pow_succ, Nat.mul_mod_left]⟩]
    rw [pow_succ, Nat.mul_div_cancel _ (by omega), ih f (by omega)]
    omega

theorem padicLog_pow (p j : Nat) (hp : 2 ≤ p) : padicLog p (p ^ j) = j :=
  padicLogAux_pow p hp j _ (Nat.lt_pow_self (by omega)).le

theorem sq_id (p k : Nat) (chi_p : Int) (f : Nat → Int) (h1 : f 1 = 1)
    (hT : ∀ n : Nat, heckeOp p k chi_p f n = f p * f n) (hp : 2 ≤ p) :
    f p * f p - f (p * p) = chi_p * ((p ^ (k - 1) : Nat) : Int) := by
  have := hT p
  simp only [heckeOp, dvd_refl, if_true, Nat.div_self (show 0 < p by omega), h1] at this
  linarith

theorem rec_id (p k : Nat) (chi_p : Int) (f : Nat → Int)
    (hT : ∀ n : Nat, heckeOp p k chi_p f n = f p * f n) (hp : 2 ≤ p) (m : Nat) :
    f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m) := by
  have := hT (p ^ (m + 1))
  have hd : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
  have e1 : p * p ^ (m + 1) = p ^ (m + 2) := by ring
  have e2 : p ^ (m + 1) / p = p ^ m := by
    rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
  simp only [heckeOp, hd, if_true, e1, e2] at this
  linarith

theorem part1 (p k : Nat) (chi_p : Int) (f : Nat → Int) (hp : 2 ≤ p) (h1 : f 1 = 1)
    (hT : ∀ n : Nat, heckeOp p k chi_p f n = f p * f n) :
      (f p * f p - f (p * p) = chi_p * ((p ^ (k - 1) : Nat) : Int)) ∧
      (∀ m : Nat,
        f (p ^ (m + 2)) = f p * f (p ^ (m + 1)) - chi_p * ((p ^ (k - 1) : Nat) : Int) * f (p ^ m)) ∧
      (∀ m : Nat,
        f (p ^ (m + 1)) * f (p ^ (m + 1)) - f (p ^ m) * f (p ^ (m + 2)) =
          (chi_p * ((p ^ (k - 1) : Nat) : Int)) ^ (m + 1)) ∧
      (chi_p = 0 → f p * f p - f (p * p) = 0 ∧ ∀ m : Nat, f (p ^ m) = (f p) ^ m) := by
  have hs := sq_id p k chi_p f h1 hT hp
  have hr := rec_id p k chi_p f hT hp
  refine ⟨hs, hr, ?_, ?_⟩
  · intro m
    induction m with
    | zero =>
      have := hr 0
      simp only [zero_add, pow_zero, pow_one] at this ⊢
      rw [this, h1]; ring
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 1) + 2 from rfl, hr (m + 1), show m + 1 + 1 = m + 2 from rfl,
        hr m, pow_succ _ (m + 1)]
      rw [hr m] at ih
      linear_combination (chi_p * ((p ^ (k - 1) : Nat) : Int)) * ih
  · intro h0
    refine ⟨by rw [hs, h0]; simp, ?_⟩
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => simp [h1]
      | 1, _ => simp
      | m + 2, ih =>
        rw [hr m, h0, ih (m + 1) (by omega)]
        ring
end OMA.P_mo_474803

open OMA.P_mo_474803 OMA.S_mo_474803 in
/-- Hecke relations at n = p^m, p-adic valuation of p^(k-1), and kernel computation of truncated eta products. -/
theorem OMA.solution : type_of% @OMA.S_mo_474803.main := by
  have rw_ok : ∀ (p k : Nat) (chi_p : Int) (f : Nat → Int),
      2 ≤ p → 1 ≤ k → (chi_p = 1 ∨ chi_p = -1) → f 1 = 1 →
      (∀ n : Nat, heckeOp p k chi_p f n = f p * f n) →
      f p * f p - f (p * p) ≠ 0 ∧ recoverWeight p (f p) (f (p * p)) = k := by
    intro p k chi f hp hk hchi h1 hT
    have hs := sq_id p k chi f h1 hT hp
    have hpos : (0 : Int) < ((p ^ (k - 1) : Nat) : Int) := by positivity
    have habs : Int.natAbs (f p * f p - f (p * p)) = p ^ (k - 1) := by
      rw [hs]; rcases hchi with rfl | rfl <;> simp
    refine ⟨?_, ?_⟩
    · rw [hs]; rcases hchi with rfl | rfl <;> omega
    · unfold recoverWeight; rw [habs, padicLog_pow _ _ hp]; omega
  refine ⟨fun p k chi f hp h1 hT => part1 p k chi f hp h1 hT, ⟨rw_ok, ?_⟩, ?_⟩
  · intro p k₁ k₂ chi₁ chi₂ f g hp hk1 hk2 hc1 hc2 hf1 hg1 hTf hTg hfp hfpp
    have a := rw_ok p k₁ chi₁ f hp hk1 hc1 hf1 hTf
    have b := rw_ok p k₂ chi₂ g hp hk2 hc2 hg1 hTg
    rw [hfp, hfpp] at a
    have hk : k₁ = k₂ := by rw [← a.2, b.2]
    subst hk
    have s1 := sq_id p k₁ chi₁ f hf1 hTf hp
    have s2 := sq_id p k₁ chi₂ g hg1 hTg hp
    rw [hfp, hfpp, s2] at s1
    have hpos : (0 : Int) < ((p ^ (k₁ - 1) : Nat) : Int) := by positivity
    refine ⟨rfl, ?_⟩
    exact (mul_right_cancel₀ hpos.ne' s1).symm
  · decide +kernel
