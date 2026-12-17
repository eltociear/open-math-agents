import OMAStatements.S_mo_237703
import Mathlib

namespace OMA.P_mo_237703
open OMA.S_mo_237703

theorem sumEq (n : Nat) (f : Nat → Int) : natSumInt n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem intPow_eq (a : Int) (n : Nat) : intPow a n = a ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, ← ih, mul_comm]; rfl

theorem mul_three (p g : Nat → Int) (hp : ∀ k, p (k + 3) = 0) (n : Nat) :
    fpsMul p g (n + 2) = p 0 * g (n + 2) + p 1 * g (n + 1) + p 2 * g n := by
  unfold fpsMul
  rw [sumEq, show n + 2 + 1 = n + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => by rw [hp k, zero_mul])]
  simp only [zero_add]
  have e1 : n + 2 - (0 + 1 + 1) = n := by omega
  have e2 : n + 2 - (0 + 1) = n + 1 := by omega
  rw [e1, e2, Nat.sub_zero]; ring

theorem mul_one' (p g : Nat → Int) : fpsMul p g 1 = p 0 * g 1 + p 1 * g 0 := by
  unfold fpsMul; rw [sumEq]; simp [Finset.sum_range_succ]

theorem mul_zero' (p g : Nat → Int) : fpsMul p g 0 = p 0 * g 0 := by
  unfold fpsMul; rw [sumEq]; simp

theorem uniq (p φ₁ φ₂ : Nat → Int) (h0 : p 0 = 1) (h1 : IsFpsInverse p φ₁)
    (h2 : IsFpsInverse p φ₂) (n : Nat) : φ₁ n = φ₂ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have a := h1 n
    have b := h2 n
    rw [← b] at a
    unfold fpsMul at a
    rw [sumEq, sumEq, Finset.sum_range_succ', Finset.sum_range_succ'] at a
    have hs : ∑ k ∈ Finset.range n, p (k + 1) * φ₁ (n - (k + 1)) =
        ∑ k ∈ Finset.range n, p (k + 1) * φ₂ (n - (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [hs, h0] at a
    simpa using a

end OMA.P_mo_237703

open OMA.S_mo_237703 OMA.P_mo_237703 in
/-- Inverse uniqueness by strong induction; three-term recursions for the inverses; ring for associativity; case splits for coefficients. -/
theorem OMA.solution : type_of% @OMA.S_mo_237703.main := by
  refine ⟨uniq, fun y => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · subst h'; simp [fglChiY]; omega
      · simp [fglChiY, show i ≠ j + 1 by omega, show j ≠ i + 1 by omega, show i ≠ j by omega,
          show j ≠ i by omega]
    · rfl
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · subst h'; simp [fglChiY]; omega
      · simp [fglChiY, show i ≠ j + 1 by omega, show j ≠ i + 1 by omega, show i ≠ j by omega,
          show j ≠ i by omega]
  · intro i
    unfold fglChiY
    split_ifs <;> simp_all [intPow] <;> omega
  · intro x z w
    unfold chiYAssocNumL chiYAssocNumR chiYAssocDenL chiYAssocDenR chiYNum chiYDen
    constructor <;> ring
  · intro n
    rcases n with _ | _ | n
    · rw [mul_zero']; simp [fglPartial2, fglAdd, fpsOne]
    · rw [mul_one']; simp [fglPartial2, fglAdd, fpsOne]
    · rw [mul_three _ _ (fun k => by simp [fglPartial2, fglAdd])]
      simp [fglPartial2, fglAdd, fpsOne]
  · intro β n
    rcases n with _ | _ | n
    · rw [mul_zero']; simp [fglPartial2, fglMul, fpsOne, intPow]
    · rw [mul_one']; simp [fglPartial2, fglMul, fpsOne, intPow]
    · rw [mul_three _ _ (fun k => by simp [fglPartial2, fglMul])]
      simp [fglPartial2, fglMul, fpsOne, intPow_eq]
      ring
  · intro y n
    have hc : ∀ n, chiYProj y (n + 1) = chiYProj y n + (-y) ^ (n + 1) := by
      intro n; unfold chiYProj; rw [← intPow_eq]; rfl
    rcases n with _ | _ | n
    · rw [mul_zero']; simp [fglPartial2, fglChiY, fpsOne, intPow, chiYProj, natSumInt]
    · rw [mul_one']; simp [fglPartial2, fglChiY, fpsOne, intPow, chiYProj, natSumInt]; ring
    · rw [mul_three _ _ (fun k => by simp [fglPartial2, fglChiY])]
      simp only [fglPartial2, fglChiY, fpsOne]
      rw [hc (n + 1), hc n]
      simp [intPow]
      ring
  · intro i j
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [fglChiY, fglMul, intPow_eq]
  · intro n
    unfold chiYProj
    rw [sumEq, Finset.sum_range_succ']
    simp [intPow_eq]
  · intro n
    have key : chiYProj 1 n = (if n % 2 = 0 then 1 else 0) ∧
        intPow (-1) n = (if n % 2 = 0 then 1 else -1) := by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        have e1 : chiYProj 1 (n + 1) = chiYProj 1 n + intPow (-1) (n + 1) := rfl
        have e2 : intPow (-1) (n + 1) = -1 * intPow (-1) n := rfl
        rw [e1, e2, ih.1, ih.2]
        constructor <;> split_ifs <;> omega
    exact key.1
  · intro n
    have h1 : ∀ k, intPow (-(-1)) k = 1 := by intro k; rw [intPow_eq]; simp
    induction n with
    | zero => simp [chiYProj, natSumInt, intPow]
    | succ n ih =>
      have e1 : chiYProj (-1) (n + 1) = chiYProj (-1) n + intPow (-(-1)) (n + 1) := rfl
      rw [e1, ih, h1]; push_cast; ring
