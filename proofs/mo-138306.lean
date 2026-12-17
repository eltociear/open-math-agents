import OMAStatements.S_mo_138306
import Mathlib

namespace OMA.P_mo_138306
open OMA.S_mo_138306

lemma closure (A B : ℚ) (P Q : Option (ℚ × ℚ)) (hP : OnEC A B P) (hQ : OnEC A B Q) :
    OnEC A B (ecAdd A P Q) := by
  rcases P with _ | ⟨x₁, y₁⟩ <;> rcases Q with _ | ⟨x₂, y₂⟩
  · trivial
  · exact hQ
  · exact hP
  · simp only [OnEC] at hP hQ
    simp only [ecAdd]
    split_ifs with h1 h2
    · trivial
    · subst h1
      have hy : y₁ = y₂ := by
        have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination hP - hQ
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h h2
      subst hy
      have hy0 : 2 * y₁ ≠ 0 := by intro h; apply h2; linarith
      show (((3 * x₁ ^ 2 + A) / (2 * y₁)) * (x₁ - (((3 * x₁ ^ 2 + A) / (2 * y₁)) ^ 2 - 2 * x₁))
          - y₁) ^ 2 = _
      set L := (3 * x₁ ^ 2 + A) / (2 * y₁) with hLdef
      have hy1 : y₁ ≠ 0 := by intro h; apply hy0; rw [h]; ring
      have hL : L * (2 * y₁) = 3 * x₁ ^ 2 + A := by rw [hLdef]; field_simp
      linear_combination hP + ((L ^ 2 - 2 * x₁) - x₁) * hL
    · have hx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      show (((y₂ - y₁) / (x₂ - x₁)) * (x₁ - (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂))
          - y₁) ^ 2 = _
      set L := (y₂ - y₁) / (x₂ - x₁) with hLdef
      have hL : L * (x₂ - x₁) = y₂ - y₁ := by rw [hLdef]; field_simp
      have key : (x₁ - x₂) * ((L * (x₁ - (L ^ 2 - x₁ - x₂)) - y₁) ^ 2 -
          ((L ^ 2 - x₁ - x₂) ^ 3 + A * (L ^ 2 - x₁ - x₂) + B)) = 0 := by
        linear_combination ((L ^ 2 - x₁ - x₂) - x₂) * hP - ((L ^ 2 - x₁ - x₂) - x₁) * hQ
          - ((L ^ 2 - x₁ - x₂) - x₁) * (L * (x₂ - x₁) + y₁ + y₂) * hL
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h1
      have := (mul_eq_zero.mp key).resolve_left hx'
      linear_combination this

end OMA.P_mo_138306

open OMA.S_mo_138306 OMA.P_mo_138306 in
/-- Polynomial identities by ring; chord/tangent closure via an interpolation identity
(the residual cubic vanishes at x₁, x₂); explicit rational arithmetic for the y²=x³-25x data. -/
theorem OMA.solution : type_of% @OMA.S_mo_138306.main := by
  have piOn : ∀ A B : ℚ, ∀ R : Option (ℚ × ℚ), OnParshin A B R → OnEC A B (parshinPi R) := by
    intro A B R hR
    rcases R with _ | ⟨x, z⟩
    · trivial
    · simp only [OnParshin] at hR
      simp only [parshinPi, OnEC]; linear_combination hR
  refine ⟨?_, ?_, ?_, closure, piOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B x; simp only [omega2, phi2]; ring
  · intro A B x; ring
  · intro A B x z hD hz hd hz3
    have z0 : z = 0 := by
      have : z ^ 3 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst z0
    apply hD
    simp only [weierstrassDisc]
    have hf : x ^ 3 + A * x + B = 0 := by linarith
    have : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
      linear_combination (27 * B - 18 * A * x) * hf + (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * hd
    rw [this]; ring
  · intro A B x hx R
    constructor
    · rintro ⟨_, h⟩
      rcases R with _ | ⟨a, z⟩
      · simp [parshinPi] at h
      · simp only [parshinPi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        have : z = 0 := pow_eq_zero_iff (by norm_num) |>.mp h2
        rw [this]
    · rintro rfl
      refine ⟨?_, by simp [parshinPi]⟩
      simp only [OnParshin]; linear_combination -hx
  · intro A B x z₀ hz hz4
    refine ⟨by simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]; intro h; apply hz; linarith, fun R => ⟨?_, ?_⟩⟩
    · rintro ⟨_, h⟩
      rcases R with _ | ⟨a, z⟩
      · simp [parshinPi] at h
      · simp only [parshinPi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        have : (z - z₀) * (z + z₀) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with h | h
        · left; rw [show z = z₀ by linarith]
        · right; rw [show z = -z₀ by linarith]
    · rintro (rfl | rfl)
      · exact ⟨hz4, rfl⟩
      · refine ⟨?_, by simp [parshinPi]⟩
        simp only [OnParshin]; linear_combination hz4
  · refine ⟨by norm_num [weierstrassDisc], ?_, ?_, ?_⟩
    · intro R hR
      rcases R with _ | ⟨x, y⟩
      · simp [ecDouble, ecAdd]
      · simp only [OnEC] at hR
        simp only [ecDouble, ecAdd, if_true]
        constructor
        · intro h
          split_ifs at h with hy
          have hy0 : y = 0 := by linarith
          subst hy0
          have : x * (x - 5) * (x + 5) = 0 := by linear_combination -hR
          rcases mul_eq_zero.mp this with h' | h'
          · rcases mul_eq_zero.mp h' with h'' | h''
            · subst h''; simp
            · right; right; left; rw [show x = 5 by linarith]
          · right; right; right; rw [show x = -5 by linarith]
        · rintro (h | h | h | h)
          · cases h
          all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp)
    · norm_num [ecAdd]
    · norm_num [ecAdd]
  · have hQ : OnEC (-25) 0 baseQ0 := by norm_num [OnEC, baseQ0]
    refine ⟨hQ, by norm_num [OnEC, targetP0], by norm_num [ecDouble, ecAdd, baseQ0, targetP0],
      fun R hR => closure _ _ _ _ (closure _ _ _ _ (piOn _ _ R hR) hQ)
        (closure _ _ _ _ (piOn _ _ R hR) hQ), trivial, by norm_num [OnParshin],
      by norm_num [OnParshin], by norm_num [OnParshin], ?_⟩
    norm_num [ecAdd, parshinPi, baseQ0, parshinCover, ecDouble, targetP0]
  · intro g; omega
