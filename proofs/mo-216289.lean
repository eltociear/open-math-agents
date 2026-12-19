import OMAStatements.S_mo_216289
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_216289
open OMA.S_mo_216289

lemma root_mul (a b : ℕ) : root (a * b) = root a * root b := by
  unfold root
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]

lemma root_sq (a : ℕ) : root a * root a = a := by
  unfold root
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

lemma root_one : root 1 = 1 := by simp [root]

lemma key (p : ℕ) (hp : 0 < p) (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    hecke p ((p : ℂ) * u) (half a) n = root p * half (hecke p u a) n := by
  simp only [hecke, half]
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right p m), if_pos (dvd_mul_right p m),
      Nat.mul_div_cancel_left m hp, root_mul p (p * m), root_mul p m]
    have := root_sq p
    linear_combination (-(u * root m * a m)) * this
  · rw [if_neg h, root_mul]
    simp only [h, if_false]
    ring

end OMA.P_mo_216289

open OMA.S_mo_216289 OMA.P_mo_216289 in
/-- Direct computation: √(pn) = √p √n and √p² = p; test the converse at the indicator of 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    unfold half
    rw [← mul_assoc, root_sq]
  · intro p hp u v
    constructor
    · intro H
      have h := H (fun k => if k = 1 then 1 else 0) p
      simp only [hecke, half, dvd_refl, if_true, Nat.div_self hp, root_one, mul_one] at h
      rw [root_mul p p, root_sq] at h
      rw [← mul_assoc, root_sq] at h
      linear_combination h
    · rintro rfl a n
      exact key p hp u a n
  · intro p k χ lam a H n
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · unfold hecke half
      simp only [Nat.cast_zero, zero_mul, zero_dvd_iff, Nat.div_zero]
      have h1 := H n
      unfold hecke at h1
      simp only [zero_mul, zero_dvd_iff, Nat.div_zero] at h1
      have h0 : root 0 = 0 := by simp [root]
      by_cases hn : n = 0
      · subst hn
        simp [h0]
      · simp only [hn, if_false, add_zero, h0, zero_mul] at h1 ⊢
    · have := key p hp (χ * (p : ℂ) ^ k) a n
      rw [show χ * (p : ℂ) ^ (k + 1) = (p : ℂ) * (χ * (p : ℂ) ^ k) by ring, this]
      unfold half
      rw [H n]
      ring
